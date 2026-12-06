/// This module contains parsers for numeric values
use crate::{basic::*, parser::*};

use std::str::FromStr;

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

/// Creates parser to read digits of arbitrary radix (at least one)
pub fn digits_radix<'a>(radix: u32) -> impl Parser<'a, &'a str> {
    take_while1(move |c| c.is_digit(radix))
}

/// Creates parser to read decimal (radix 10) digits (at least one)
pub fn digits<'a>() -> impl Parser<'a, &'a str> {
    digits_radix(10)
}

/// Creates parser to parse unsigned integer from string
pub fn unsigned_int<'a, T>() -> impl Parser<'a, T>
where
    T: Uint,
{
    digits().map_parse(from_str())
}

/// Creates parser to parses signed integer from string
pub fn signed_int<'a, T>() -> impl Parser<'a, T>
where
    T: Int,
{
    tag("-")
        .or(tag(""))
        .and(digits())
        .recognize()
        .map_parse(from_str::<'a, T>())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_digits() {
        let res = digits().parse("123abc");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "123");
        assert_eq!(res.unwrap().residual, "abc");

        let res = digits().parse("123");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "123");
        assert_eq!(res.unwrap().residual, "");

        // No digits is a failure
        assert!(digits().parse("abc").is_none());
        assert!(digits().parse("abc123").is_none());
        assert!(digits().parse("").is_none());

        // Hex letters are not decimal digits
        let res = digits().parse("12ab");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "12");
        assert_eq!(res.unwrap().residual, "ab");
    }

    #[test]
    fn test_digits_radix() {
        let res = digits_radix(16).parse("ff09xyz");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "ff09");
        assert_eq!(res.unwrap().residual, "xyz");

        let res = digits_radix(16).parse("FfAa");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "FfAa");
        assert_eq!(res.unwrap().residual, "");

        let res = digits_radix(2).parse("1012");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "101");
        assert_eq!(res.unwrap().residual, "2");

        let res = digits_radix(8).parse("1789");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, "17");
        assert_eq!(res.unwrap().residual, "89");

        assert!(digits_radix(2).parse("xyz").is_none());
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

        // Sign without digits
        assert!(signed_int::<i32>().parse("-").is_none());

        // Boundaries
        let res = signed_int::<i32>().parse("-2147483648").unwrap();
        assert_eq!(res.value, i32::MIN);
        assert_eq!(res.residual, "");

        let res = signed_int::<i32>().parse("2147483647").unwrap();
        assert_eq!(res.value, i32::MAX);

        // Overflow fails instead of wrapping
        assert!(signed_int::<i32>().parse("-2147483649").is_none());
        assert!(signed_int::<i32>().parse("2147483648").is_none());
    }
}
