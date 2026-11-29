/// This module contains common higher-level to parse different values
use crate::{base::*, types::*};

use std::{ops::Neg, str::FromStr};

/// Creates a parser to skip a whitespace
pub fn whitespace<'a>() -> impl Parser<'a, ()> {
    take_while(|c| c.is_whitespace()).map(|_| ())
    //|str| take_while(|c| c.is_whitespace())(str).and_then(|res| Some(Parsed::new((), res.residual)))
}

/// Creates parser that wraps `str.parse::<T>()` to Parser API.
/// Parses *entire* string to `T`
pub fn from_str<'a, T>() -> impl Parser<'a, T>
where
    T: FromStr,
{
    |s: &'a str| s.parse::<T>().ok().map(|number| Parsed::new(number, ""))
}

// Helper macro to impl trait for multiple types and reduce boilerplate
macro_rules! impl_trait {
    ($trait:ident, $($t:ty),*) => {
        $(impl $trait for $t {})*
    };
}

/// Empty trait to bound generic parameter to any primitive unsigned integer type
// TODO: use `num_traits` crate
pub trait Uint: FromStr {}
impl_trait!(Uint, u8, u16, u32, u64, u128, usize);

/// Empty trait to bound generic parameter to any primitive signed integer type
pub trait Int: FromStr {}
impl_trait!(Int, i8, i16, i32, i64, i128, isize);

/// Creates parser to read out digits
pub fn digits<'a>() -> impl Parser<'a, &'a str> {
    take_while(|c| c.is_ascii_digit())
}

/// Creates parser to parse unsigned integer from string
pub fn unsigned_int<'a, T>() -> impl Parser<'a, T>
where
    T: Uint,
{
    digits().bind(from_str())
}

/// Creates parser to parses signed integer from string
pub fn signed_int<'a, T>() -> impl Parser<'a, T>
where
    T: Int,
    T: Neg<Output = T>,
{
    // str.parse::<T> can parse sign itself. However, when I check for sign
    // by tag(), it consumes the sign char. Ideally, we have to check without
    // consumption but it's not possible with current API.
    // TODO: improve
    let sign = tag("-").or(tag(""));
    let number = digits().bind(from_str::<'a, T>());
    sign.and(number).map(|(sign, number)| match sign {
        "-" => -number,
        _ => number,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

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
    fn test_from_str() {
        let res = from_str::<u32>().parse("123");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, 123);
        assert_eq!(res.unwrap().residual, "")
    }

    #[test]
    fn test_unsigned_number() {
        let res = unsigned_int::<u32>().parse("1234");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, 1234);
        assert_eq!(res.unwrap().residual, "");

        let res = unsigned_int::<u32>().parse("1234hello");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, 1234);
        assert_eq!(res.unwrap().residual, "hello");

        let res = unsigned_int::<u32>().parse("hello");
        assert!(res.is_none());
    }

    #[test]
    fn test_signed_number() {
        let res = signed_int::<i32>().parse("1234");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, 1234);
        assert_eq!(res.unwrap().residual, "");

        let res = signed_int::<i32>().parse("-1234");
        assert_eq!(res.is_some(), true);
        assert_eq!(res.unwrap().value, -1234);
        assert_eq!(res.unwrap().residual, "");

        let res = signed_int::<i32>().parse("-1234hello");
        assert_eq!(res.is_some(), true);
        assert_eq!(res.unwrap().value, -1234);
        assert_eq!(res.unwrap().residual, "hello");

        let res = signed_int::<i32>().parse("hello");
        assert_eq!(res.is_none(), true);
    }
}
