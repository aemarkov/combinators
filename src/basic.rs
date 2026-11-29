/// This module contains basic parsers
use crate::parser::*;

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

/// Takes a characters while predicate is true
pub fn take_while<'a, F>(f: F) -> impl Parser<'a, &'a str>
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

/// Creates a parser to skip a whitespace
pub fn whitespace<'a>() -> impl Parser<'a, ()> {
    take_while(|c| c.is_whitespace()).map(|_| ())
    //|str| take_while(|c| c.is_whitespace())(str).and_then(|res| Some(Parsed::new((), res.residual)))
}

#[cfg(test)]
mod tests {
    use super::*;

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
    fn test_take_while() {
        let res = take_while(|c| c.is_alphabetic()).parse("привет123");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "привет");
        assert_eq!(res.unwrap().residual, "123");

        let res = take_while(|c| c.is_alphabetic()).parse("привет");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "привет");
        assert_eq!(res.unwrap().residual, "");

        let res = take_while(|c| c.is_alphabetic()).parse("123привет");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "");
        assert_eq!(res.unwrap().residual, "123привет");

        // predicate that is true for '\0' must not affect the end-of-input handling
        let res = take_while(|c| c != ';').parse("abc");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "abc");
        assert_eq!(res.unwrap().residual, "");

        let res = take_while(|c| !c.is_whitespace()).parse("abc");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "abc");
        assert_eq!(res.unwrap().residual, "");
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
}
