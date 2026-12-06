/// This module contains basic parsers
use crate::parser::*;

use std::str::FromStr;

pub fn id<'a>() -> impl Parser<'a, ()> {
    move |s| Some(Parsed::new((), s))
}

/// Creates a parsed which expects a given string
pub fn tag<'a, 'b>(tag: &'b str) -> impl Parser<'a, &'a str> + 'b {
    move |s: &'a str| {
        if s.starts_with(tag) {
            let (value, residual) = s.split_at(tag.len());
            Some(Parsed::new(value, residual))
        } else {
            None
        }
    }
}

/// Takes a specific number of characters
pub fn take<'a>(n: usize) -> impl Parser<'a, &'a str> {
    move |s: &'a str| {
        let byte_offset = s
            .char_indices()
            .map(|(i, _)| i)
            // add extra iteration, because nth(s.len()) points one position behind the
            // string
            .chain(std::iter::once(s.len()))
            .nth(n)?;
        let (value, residual) = s.split_at(byte_offset);
        Some(Parsed::new(value, residual))
    }
}

/// Takes characters while predicate is true (like `*` in RegEx)
/// Always succeeds, the result may be an empty string
pub fn take_while0<'a, F>(f: F) -> impl Parser<'a, &'a str>
where
    F: Fn(char) -> bool,
{
    move |s: &'a str| {
        let byte_offset = s
            .char_indices()
            .find(|&(_, c)| !f(c))
            .map_or(s.len(), |(i, _)| i);
        let (value, residual) = s.split_at(byte_offset);
        Some(Parsed::new(value, residual))
    }
}

/// Takes characters while predicate is true, at least one (like `+` in RegEx)
pub fn take_while1<'a, F>(f: F) -> impl Parser<'a, &'a str>
where
    F: Fn(char) -> bool,
{
    take_while0(f).map_opt(|s| (!s.is_empty()).then_some(s))
}

/// Creates a parser to skip a whitespace
pub fn whitespace<'a>() -> impl Parser<'a, ()> {
    take_while0(|c| c.is_whitespace()).map(|_| ())
}

/// Creates a parser that ignores the whitespace around the matching input
pub fn trim<'a, T, P>(p: P) -> impl Parser<'a, T>
where
    P: Parser<'a, T>,
{
    (whitespace(), p, whitespace()).and().map(|(_, p, _)| p)
}

/// Creates parser that wraps `str.parse::<T>()` to Parser API.
/// Parses *entire* string to `T`
pub fn from_str<'a, T>() -> impl Parser<'a, T>
where
    T: FromStr,
{
    |s: &'a str| s.parse::<T>().ok().map(|number| Parsed::new(number, ""))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_id() {
        let res = id().parse("abc");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, ());
        assert_eq!(res.unwrap().residual, "abc");

        let res = id().parse("");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, ());
        assert_eq!(res.unwrap().residual, "");
    }

    #[test]
    fn test_tag() {
        let res = tag("abc").parse("abc123");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "abc");
        assert_eq!(res.unwrap().residual, "123");

        let res = tag("abc").parse("abc");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "abc");
        assert_eq!(res.unwrap().residual, "");

        let res = tag("").parse("abc");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "");
        assert_eq!(res.unwrap().residual, "abc");

        let res = tag("abc").parse("123");
        assert!(res.is_none());
    }

    #[test]
    fn test_take() {
        let res = take(6).parse("приветмир");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "привет");
        assert_eq!(res.unwrap().residual, "мир");

        let res = take(6).parse("привет");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "привет");
        assert_eq!(res.unwrap().residual, "");

        let res = take(6).parse("прив");
        assert!(res.is_none());
    }

    #[test]
    fn test_take_while0() {
        let res = take_while0(|c| c.is_alphabetic()).parse("привет123");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "привет");
        assert_eq!(res.unwrap().residual, "123");

        let res = take_while0(|c| c.is_alphabetic()).parse("привет");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "привет");
        assert_eq!(res.unwrap().residual, "");

        let res = take_while0(|c| c.is_alphabetic()).parse("123привет");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "");
        assert_eq!(res.unwrap().residual, "123привет");

        // predicate that is true for '\0' must not affect the end-of-input handling
        let res = take_while0(|c| c != ';').parse("abc");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "abc");
        assert_eq!(res.unwrap().residual, "");

        let res = take_while0(|c| !c.is_whitespace()).parse("abc");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "abc");
        assert_eq!(res.unwrap().residual, "");
    }

    #[test]
    fn test_take_while1() {
        let res = take_while1(|c| c.is_alphabetic()).parse("привет123");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "привет");
        assert_eq!(res.unwrap().residual, "123");

        let res = take_while1(|c| c.is_alphabetic()).parse("привет");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "привет");
        assert_eq!(res.unwrap().residual, "");

        // Nothing taken is a failure, unlike take_while0
        assert!(take_while1(|c| c.is_alphabetic())
            .parse("123привет")
            .is_none());
        assert!(take_while1(|c| c.is_alphabetic()).parse("").is_none());
    }

    #[test]
    fn test_whitespace() {
        let res = whitespace().parse("hello");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, ());
        assert_eq!(res.unwrap().residual, "hello");

        let res = whitespace().parse("    hello");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, ());
        assert_eq!(res.unwrap().residual, "hello");

        let res = whitespace().parse("    ");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, ());
        assert_eq!(res.unwrap().residual, "");
    }

    #[test]
    fn test_trim() {
        let mut parser = trim(tag("abc"));

        let res = parser.parse("abc123");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, ("abc"));
        assert_eq!(res.unwrap().residual, "123");

        let res = parser.parse("   abc123");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, ("abc"));
        assert_eq!(res.unwrap().residual, "123");

        let res = parser.parse("abc   123");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, ("abc"));
        assert_eq!(res.unwrap().residual, "123");

        let res = parser.parse("  abc  123");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, ("abc"));
        assert_eq!(res.unwrap().residual, "123");

        let res = parser.parse("  ab123");
        assert!(res.is_none());
    }

    #[test]
    fn test_from_str() {
        let res = from_str::<u32>().parse("123");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, 123);
        assert_eq!(res.unwrap().residual, "")
    }
}
