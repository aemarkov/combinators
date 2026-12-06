use core::ops::FnMut;

/// This module contains core types used by combinators library

/// Result of the parsing
/// `a`        - lefetime of residual, similar as input string lifetime
/// `T`        - type of parsed value
#[derive(Debug, Clone, Copy)] // TODO: review traits
pub struct Parsed<'a, T> {
    /// `value`    - parsed value
    pub value: T,
    /// `residual` - rest of the string not parsed
    pub residual: &'a str,
}

impl<'a, T> Parsed<'a, T> {
    pub fn new(value: T, residual: &'a str) -> Self {
        Parsed { value, residual }
    }
}

/// Result of the parsing
/// Some - parsing successful
/// None - parsing failed
/// `a`  - lefetime of residual, similar as input string lifetime
/// `T`  - type of parsed value
pub type ParserResult<'a, T> = Option<Parsed<'a, T>>;

/// Any parser implements this trait
/// `a` - lefetime of residual, similar as input string lifetime
/// `T` - type of parsed value
/// NOTE: Sized is used to allow methods that consume self
pub trait Parser<'a, T>: Sized {
    fn parse(&mut self, s: &'a str) -> ParserResult<'a, T>;

    /// Combines two parsers to parse both subsequent expressions:
    /// ```text
    /// EXPR -> EXPR1 EXPR2
    /// ```
    fn and<T2, P2>(mut self, mut p2: P2) -> impl Parser<'a, (T, T2)>
    where
        P2: Parser<'a, T2>,
    {
        move |s: &'a str| {
            let res1 = self.parse(s)?;
            let res2 = p2.parse(res1.residual)?;
            Some(Parsed::new((res1.value, res2.value), res2.residual))
        }
    }

    /// Combines two parsers to parse either first expression or another
    /// ```text
    /// EXPR -> EXPR1
    ///      |  EXPR2
    /// ```
    fn or<P2>(mut self, mut p2: P2) -> impl Parser<'a, T>
    where
        P2: Parser<'a, T>,
    {
        move |s: &'a str| self.parse(s).or_else(|| p2.parse(s))
    }

    /// Maps parser `str -> ParserResult<T>` to the parser `str -> ParserResult<T2>`
    /// by applying a function T -> U
    fn map<F, T2>(mut self, mut f: F) -> impl Parser<'a, T2>
    where
        F: FnMut(T) -> T2,
    {
        move |s: &'a str| {
            self.parse(s)
                .map(|res| Parsed::new(f(res.value), res.residual))
        }
    }

    /// Maps parser `str -> ParserResult<T>` to the parser `str -> ParserResult<T2>`
    /// by applying a function T -> Option<U>
    /// Very useful, because parsing the string may fail
    fn map_opt<F, T2>(mut self, mut f: F) -> impl Parser<'a, T2>
    where
        F: FnMut(T) -> Option<T2>,
    {
        move |s: &'a str| {
            self.parse(s)
                .and_then(|res1| f(res1.value).map(|res2| Parsed::new(res2, res1.residual)))
        }
    }

    /// Maps parser `str -> ParserResult<T>` to the parser `str -> ParserResult<T2>` by
    /// parsing a value with a nested parser `P`.
    /// Nested parser should consume entire input to success
    fn map_parse<P, T2>(mut self, mut p: P) -> impl Parser<'a, T2>
    where
        Self: Parser<'a, &'a str>,
        P: Parser<'a, T2>,
    {
        move |s: &'a str| {
            let res1 = self.parse(s)?;
            let res2 = p.parse(res1.value)?;
            //Some(Parsed::new(res2.value, res1.residual))
            if res2.residual.is_empty() {
                return Some(Parsed::new(res2.value, res1.residual));
            } else {
                return None;
            }
        }
    }

    /// Parses the rest of the input based on the result of first parsing
    /// Also can be known as monadic bind or flatmap
    fn and_then<F, P, T2>(mut self, mut f: F) -> impl Parser<'a, T2>
    where
        F: FnMut(T) -> P,
        P: Parser<'a, T2>,
    {
        move |s: &'a str| {
            let res = self.parse(s)?;
            f(res.value).parse(res.residual)
        }
    }

    /// "Look ahead" - check if input satisfy parser, but do not consume it
    fn peek(mut self) -> impl Parser<'a, T> {
        move |s: &'a str| {
            let res = self.parse(s)?;
            Some(Parsed::new(res.value, s))
        }
    }

    /// Takes the parser 0 or more times (like `*` in RegEx)
    /// NOTE: stops as soon as the parser succeeds without consuming any input
    /// (the value of that last match is dropped), otherwise it would loop forever
    fn many0(mut self) -> impl Parser<'a, Vec<T>> {
        move |s: &'a str| {
            let mut results: Vec<T> = vec![];
            let mut s_ = s;
            while let Some(res) = self.parse(s_) {
                if res.residual.len() == s_.len() {
                    break;
                }
                results.push(res.value);
                s_ = res.residual;
            }
            Some(Parsed::new(results, s_))
        }
    }

    /// Takes the parser 0 or more times (like `*` in RegEx) and folds it (compute single
    /// value).
    /// NOTE: stops as soon as the parser succeeds without consuming any input
    /// (the value of that last match is dropped), otherwise it would loop forever
    fn many0_fold<T2, F, I>(mut self, init: I, mut f: F) -> impl Parser<'a, T2>
    where
        F: FnMut(T2, T) -> T2,
        I: Fn() -> T2,
    {
        move |s: &'a str| {
            let mut acc = init();
            let mut s_ = s;
            while let Some(res) = self.parse(s_) {
                if res.residual.len() == s_.len() {
                    break;
                }
                acc = f(acc, res.value);
                s_ = res.residual;
            }
            Some(Parsed::new(acc, s_))
        }
    }

    /// Takes the parser 1 or more times (like `+` in RegEx)
    fn many1(self) -> impl Parser<'a, Vec<T>> {
        self.many0().map_opt(|v| (!v.is_empty()).then_some(v))
    }

    /// Takes the parser 1 or more times (like `+` in RegEx) and folds it (compute single
    /// value)
    /// NOTE: like `many1`, fails if nothing was consumed
    fn many1_fold<T2, F, I>(mut self, init: I, mut f: F) -> impl Parser<'a, T2>
    where
        F: FnMut(T2, T) -> T2,
        I: Fn() -> T2,
    {
        move |s: &'a str| {
            let mut acc = init();
            let mut s_ = s;
            while let Some(res) = self.parse(s_) {
                if res.residual.len() == s_.len() {
                    break;
                }
                acc = f(acc, res.value);
                s_ = res.residual;
            }
            (s_.len() != s.len()).then(|| Parsed::new(acc, s_))
        }
    }

    /// Takes the parses 0 or 1 times
    /// In other words, transform from None to Parsed{None, residual}
    fn opt(mut self) -> impl Parser<'a, Option<T>> {
        move |s: &'a str| match self.parse(s) {
            Some(res) => Some(Parsed::new(Some(res.value), res.residual)),
            None => Some(Parsed::new(None, s)),
        }
    }

    /// Returns a slice of input consumed by `self` instead of parsed value
    fn recognize(mut self) -> impl Parser<'a, &'a str> {
        move |s: &'a str| {
            let res = self.parse(s)?;
            // residual is always a suffix of `s`
            let consumed = &s[..s.len() - res.residual.len()];
            Some(Parsed::new(consumed, res.residual))
        }
    }
}

/// Helper trait to apply `and()` combinator to a tuple of two elements
/// `(p1, p2).and()`
pub trait And2<'a, T1, T2> {
    fn and(self) -> impl Parser<'a, (T1, T2)>;
}

impl<'a, P1, P2, T1, T2> And2<'a, T1, T2> for (P1, P2)
where
    P1: Parser<'a, T1>,
    P2: Parser<'a, T2>,
{
    fn and(mut self) -> impl Parser<'a, (T1, T2)> {
        move |s: &'a str| {
            let res1 = self.0.parse(s)?;
            let res2 = self.1.parse(res1.residual)?;
            Some(Parsed::new((res1.value, res2.value), res2.residual))
        }
    }
}

/// Helper trait to apply `and()` combinator to a tuple of three elements
/// `(p1, p2).and()`
pub trait And3<'a, T1, T2, T3> {
    fn and(self) -> impl Parser<'a, (T1, T2, T3)>;
}

impl<'a, P1, P2, P3, T1, T2, T3> And3<'a, T1, T2, T3> for (P1, P2, P3)
where
    P1: Parser<'a, T1>,
    P2: Parser<'a, T2>,
    P3: Parser<'a, T3>,
{
    fn and(mut self) -> impl Parser<'a, (T1, T2, T3)> {
        move |s: &'a str| {
            let res1 = self.0.parse(s)?;
            let res2 = self.1.parse(res1.residual)?;
            let res3 = self.2.parse(res2.residual)?;
            Some(Parsed::new(
                (res1.value, res2.value, res3.value),
                res3.residual,
            ))
        }
    }
}

/// Helper trait to apply `and()` combinator to a tuple of four elements
/// `(p1, p2, p3, p4).and()
pub trait And4<'a, T1, T2, T3, T4> {
    fn and(self) -> impl Parser<'a, (T1, T2, T3, T4)>;
}

impl<'a, P1, P2, P3, P4, T1, T2, T3, T4> And4<'a, T1, T2, T3, T4> for (P1, P2, P3, P4)
where
    P1: Parser<'a, T1>,
    P2: Parser<'a, T2>,
    P3: Parser<'a, T3>,
    P4: Parser<'a, T4>,
{
    fn and(mut self) -> impl Parser<'a, (T1, T2, T3, T4)> {
        move |s: &'a str| {
            let res1 = self.0.parse(s)?;
            let res2 = self.1.parse(res1.residual)?;
            let res3 = self.2.parse(res2.residual)?;
            let res4 = self.3.parse(res3.residual)?;
            Some(Parsed::new(
                (res1.value, res2.value, res3.value, res4.value),
                res4.residual,
            ))
        }
    }
}

/// Implements Parser trait for any function with signature
/// `(&'a str) -> ParserResult<'a, T>`
/// Therefore simple, stateless parsers can be implemented as a single function without
/// struct + impl boilerplate
impl<'a, T, F> Parser<'a, T> for F
where
    F: FnMut(&'a str) -> ParserResult<'a, T>,
{
    fn parse(&mut self, s: &'a str) -> ParserResult<'a, T> {
        self(s)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{basic::*, signed_int, unsigned_int};

    #[test]
    fn test_and2() {
        let res = tag("abc").and(tag("def")).parse("abcdef123");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, ("abc", "def"));
        assert_eq!(res.unwrap().residual, "123");

        let res = tag("abc").and(tag("def")).parse("abcdef");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, ("abc", "def"));
        assert_eq!(res.unwrap().residual, "");

        let res = tag("abc").and(tag("def")).parse("def");
        assert!(res.is_none());

        let res = tag("abc").and(tag("def")).parse("abc");
        assert!(res.is_none());
    }

    #[test]
    fn test_tuple2_and() {
        let res = (tag("abc"), tag("def")).and().parse("abcdef123");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, ("abc", "def"));
        assert_eq!(res.unwrap().residual, "123");
    }

    #[test]
    fn test_tuple3_and() {
        let res = (tag("ab"), tag("cd"), tag("ef")).and().parse("abcdef123");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, ("ab", "cd", "ef"));
        assert_eq!(res.unwrap().residual, "123");
    }

    #[test]
    fn test_tuple4_and() {
        let res = (tag("ab"), tag("cd"), tag("ef"), tag("gh"))
            .and()
            .parse("abcdefgh123");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, ("ab", "cd", "ef", "gh"));
        assert_eq!(res.unwrap().residual, "123");
    }

    #[test]
    fn test_or() {
        let res = tag("abc").or(tag("def")).parse("abcdef123");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "abc");
        assert_eq!(res.unwrap().residual, "def123");

        let res = tag("abc").or(tag("def")).parse("abc123");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "abc");
        assert_eq!(res.unwrap().residual, "123");

        let res = tag("abc").or(tag("def")).parse("def123");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "def");
        assert_eq!(res.unwrap().residual, "123");

        let res = tag("abc").or(tag("def")).parse("123");
        assert!(res.is_none());
    }

    #[test]
    fn test_map() {
        let res = tag("abc").map(|x| x.len()).parse("abc123");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, 3);
        assert_eq!(res.unwrap().residual, "123");

        let res = tag("abc").map(|x| x.len()).parse("123");
        assert!(res.is_none());
    }

    #[test]
    fn test_map_opt() {
        // Parse string first, then transform result with T->Option<U> function
        let f = |s: &str| s.parse::<i32>().ok();

        let res = take(3).map_opt(f).parse("123abc");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, 123);
        assert_eq!(res.unwrap().residual, "abc");

        // First parser fails
        let res = take(3).map_opt(f).parse("12");
        assert!(res.is_none());

        // Second parser fails
        let res = take(3).map_opt(f).parse("12abc");
        assert!(res.is_none());
    }

    #[test]
    fn test_map_parse() {
        // Parse string first, then parse the result with nested parser
        // Difference from previous: parser, not a simple function
        // Simple parser that parses string to number
        let numeric_parser = |s: &str| s.parse::<i32>().ok().map(|value| Parsed::new(value, ""));

        let res = take(3).map_parse(numeric_parser).parse("123abc");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, 123);
        assert_eq!(res.unwrap().residual, "abc");

        // Outer parser fails
        let res = take(3).map_parse(numeric_parser).parse("12");
        assert!(res.is_none());

        // Inner parser fails
        let res = take(3).map_parse(numeric_parser).parse("12abc");
        assert!(res.is_none());

        // Inner parse consumes not all input
        let res = take(3).map_parse(tag("ab")).parse("abcd");
        assert!(res.is_none());
    }

    #[test]
    fn test_and_then() {
        // Example: calc simple expression
        let p = || {
            unsigned_int::<u32>()
                .and_then(|a| tag("+").and(unsigned_int::<u32>()).map(move |(_, b)| a + b))
        };

        let res = p().parse("1+2");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, 3);

        let res = p().parse("a+2");
        assert!(res.is_none());

        let res = p().parse("1+b");
        assert!(res.is_none());
    }

    #[test]
    fn test_peek() {
        let mut parser = tag("abc").peek();

        let res = parser.parse("abcdef");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "abc");
        assert_eq!(res.unwrap().residual, "abcdef");

        let res = parser.parse("abdef");
        assert!(res.is_none());
    }

    #[test]
    fn test_recognize() {
        // Returns consumed input, not the parsed value
        let res = tag("ab").and(tag("cd")).recognize().parse("abcdef");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "abcd");
        assert_eq!(res.unwrap().residual, "ef");

        // Whole input consumed
        let res = tag("ab").and(tag("cd")).recognize().parse("abcd");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "abcd");
        assert_eq!(res.unwrap().residual, "");

        // Nothing consumed
        let res = tag("").recognize().parse("abc");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "");
        assert_eq!(res.unwrap().residual, "abc");

        // Multibyte characters
        let res = take(3).recognize().parse("приветмир");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "при");
        assert_eq!(res.unwrap().residual, "ветмир");

        // Inner parser fails
        let res = tag("ab").and(tag("cd")).recognize().parse("abxx");
        assert!(res.is_none());
    }

    #[test]
    fn test_many0() {
        let res = tag("ab").many0().parse("ababc").unwrap();
        assert_eq!(res.value, vec!["ab", "ab"]);
        assert_eq!(res.residual, "c");

        // Whole input consumed
        let res = tag("ab").many0().parse("abab").unwrap();
        assert_eq!(res.value, vec!["ab", "ab"]);
        assert_eq!(res.residual, "");

        // Zero matches is still a success
        let res = tag("ab").many0().parse("xyz").unwrap();
        assert!(res.value.is_empty());
        assert_eq!(res.residual, "xyz");

        // Empty input
        let res = tag("ab").many0().parse("").unwrap();
        assert!(res.value.is_empty());
        assert_eq!(res.residual, "");
    }

    #[test]
    fn test_many_no_progress() {
        // Parser that succeeds without consuming input must not loop forever
        let res = tag("").many0().parse("abc").unwrap();
        assert!(res.value.is_empty());
        assert_eq!(res.residual, "abc");

        let res = tag("").many0().parse("").unwrap();
        assert!(res.value.is_empty());
        assert_eq!(res.residual, "");

        // Same for a real parser that matches an empty prefix
        let res = take_while(|c| c == 'x').many0().parse("abc").unwrap();
        assert!(res.value.is_empty());
        assert_eq!(res.residual, "abc");

        // Progress is kept until the parser stops consuming
        let res = take_while(|c| c == 'x').many0().parse("xxabc").unwrap();
        assert_eq!(res.value, vec!["xx"]);
        assert_eq!(res.residual, "abc");

        // Nothing consumed means nothing matched for many1
        assert!(tag("").many1().parse("abc").is_none());
        assert!(take_while(|c| c == 'x').many1().parse("abc").is_none());
    }

    #[test]
    fn test_many1() {
        let res = tag("ab").many1().parse("ababc").unwrap();
        assert_eq!(res.value, vec!["ab", "ab"]);
        assert_eq!(res.residual, "c");

        let res = tag("ab").many1().parse("ab").unwrap();
        assert_eq!(res.value, vec!["ab"]);
        assert_eq!(res.residual, "");

        // Zero matches is a failure
        assert!(tag("ab").many1().parse("xyz").is_none());
        assert!(tag("ab").many1().parse("").is_none());
    }

    #[test]
    fn test_many1_fold() {
        let res = tag("ab")
            .many1_fold(|| 0, |acc, _| acc + 1)
            .parse("ababc")
            .unwrap();
        assert_eq!(res.value, 2);
        assert_eq!(res.residual, "c");

        // Zero matches fail, unlike many0_fold
        assert!(tag("ab")
            .many1_fold(|| 0, |acc, _| acc + 1)
            .parse("xyz")
            .is_none());
        // Nothing consumed means nothing matched
        assert!(tag("")
            .many1_fold(|| 0, |acc, _| acc + 1)
            .parse("abc")
            .is_none());
    }

    #[test]
    fn test_opt() {
        let res = tag("ab").opt().parse("abc").unwrap();
        assert_eq!(res.value, Some("ab"));
        assert_eq!(res.residual, "c");

        // Failure is turned into success without consuming input
        let res = tag("ab").opt().parse("xyz").unwrap();
        assert_eq!(res.value, None);
        assert_eq!(res.residual, "xyz");

        let res = tag("ab").opt().parse("").unwrap();
        assert_eq!(res.value, None);
        assert_eq!(res.residual, "");
    }
}
