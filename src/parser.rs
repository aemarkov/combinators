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
    fn and_then<F, T2>(mut self, mut f: F) -> impl Parser<'a, T2>
    where
        F: FnMut(T) -> Option<T2>,
    {
        move |s: &'a str| {
            self.parse(s)
                .and_then(|res1| f(res1.value).map(|res2| Parsed::new(res2, res1.residual)))
        }
    }

    /// Maps parser `str -> ParserResult<T>` to the parser `str -> ParserResult<T2>` by
    /// parsing a value with a parser `P`.
    /// Apply function T -> impl Parser<T2> to `Parsed.value`.
    /// NOTE: residual of the P is lost
    fn bind<P, T2>(mut self, mut p: P) -> impl Parser<'a, T2>
    where
        Self: Parser<'a, &'a str>,
        P: Parser<'a, T2>,
    {
        move |s: &'a str| {
            let res1 = self.parse(s)?;
            let res2 = p.parse(res1.value)?;
            Some(Parsed::new(res2.value, res1.residual))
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
    use crate::basic::*;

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
    fn test_and_then() {
        // Parse string first, then transform result with T->Option<U> function
        let f = |s: &str| s.parse::<i32>().ok();

        let res = take(3).and_then(f).parse("123abc");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, 123);
        assert_eq!(res.unwrap().residual, "abc");

        // First parser fails
        let res = take(3).and_then(f).parse("12");
        assert!(res.is_none());

        // Second parser fails
        let res = take(3).and_then(f).parse("12abc");
        assert!(res.is_none());
    }

    #[test]
    fn test_bind() {
        // Parse string first, then parse the result with nested parser
        // Difference from previous: parser, not a simple function
        // Simple parser that parses string to number
        let numeric_parser = |s: &str| s.parse::<i32>().ok().map(|value| Parsed::new(value, ""));

        let res = take(3).bind(numeric_parser).parse("123abc");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, 123);
        assert_eq!(res.unwrap().residual, "abc");

        // First parser fails
        let res = take(3).bind(numeric_parser).parse("12");
        assert!(res.is_none());

        // Second parser fails
        let res = take(3).bind(numeric_parser).parse("12abc");
        assert!(res.is_none());
    }
}
