use combinators::*;

/* Parses color in various formats
 - hex: #aabbcc
 - rgb: rgb(170, 187, 204)
*/

type Color = (u8, u8, u8);

/// Parses HEX color, e.g. #aabbcc
fn hex_color<'a>() -> impl Parser<'a, Color> {
    (tag("#"), hex_byte(), hex_byte(), hex_byte())
        .and()
        .map(|(_, r, g, b)| (r, g, b))
}

/// Parses 2-digits HEX byte, e.g. "aa"
fn hex_byte<'a>() -> impl Parser<'a, u8> {
    take(2).and_then(|x| u8::from_str_radix(x, 16).ok())
}

/// Parses rgb color, e.g. rgb(10, 20, 30) with any spaces with braces
fn rgb_color<'a>() -> impl Parser<'a, Color> {
    (tag("rgb("), triplet(), tag(")"))
        .and()
        .map(|(_, rgb, _)| return rgb)
}

/// Parses three comma separated decimals, e.g. 10, 20, 30
fn triplet<'a>() -> impl Parser<'a, (u8, u8, u8)> {
    (
        number_with_comma(),
        number_with_comma(),
        number_with_space(),
    )
        .and()
}

/// Parses decimal with spaces and comma, e.g. "  10  ,"
fn number_with_comma<'a>() -> impl Parser<'a, u8> {
    number_with_space().and(tag(",")).map(|(x, _)| x)
}

/// Parses decimal with spaces around, e.g. " 10  "
fn number_with_space<'a>() -> impl Parser<'a, u8> {
    (whitespace(), unsigned_int::<u8>(), whitespace())
        .and()
        .map(|(_, x, _)| x)
}

/// Parses either hex or rgb color
fn color<'a>() -> impl Parser<'a, Color> {
    rgb_color().or(hex_color())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_hex_byte() {
        let res = hex_byte().parse("abcdef");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, 0xab);
        assert_eq!(res.unwrap().residual, "cdef");

        let res = hex_byte().parse("a");
        assert!(res.is_none());
    }

    #[test]
    fn test_hex_color() {
        let res = hex_color().parse("#abcdefblabla");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, (0xab, 0xcd, 0xef));
        assert_eq!(res.unwrap().residual, "blabla");

        let res = hex_color().parse("abcde");
        assert!(res.is_none());
    }

    #[test]
    fn test_rgb_color() {
        let res = rgb_color().parse("rgb( 220, 230 , 100   )bla");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, (220, 230, 100));
        assert_eq!(res.unwrap().residual, "bla");

        let res = rgb_color().parse("rgb(220, 230");
        assert!(res.is_none());
    }

    #[test]
    fn test_color() {
        let res = color().parse("rgb( 220, 230 , 100   )bla");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, (220, 230, 100));
        assert_eq!(res.unwrap().residual, "bla");

        let res = color().parse("rgb(220, 230");
        assert!(res.is_none());

        let res = color().parse("#abcdefbla");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, (0xab, 0xcd, 0xef));
        assert_eq!(res.unwrap().residual, "bla");

        let res = color().parse("#ab");
        assert!(res.is_none());
    }
}

fn parse_args() -> Option<String> {
    if std::env::args().len() != 2 {
        return None;
    }

    return std::env::args().nth(1);
}

fn main() {
    if let Some(input) = parse_args() {
        if let Some(color) = color().parse(&input) {
            println!("Color: {:?}", color.value);
        } else {
            println!("Invalid format");
        }
    } else {
        println!("Invalid arguments");
    }
}
