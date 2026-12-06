use combinators::*;

/* Parses color in various formats
 - hex: #aabbcc
 - rgb: rgb(170, 187, 204)
*/

type Color = (u8, u8, u8);

/// Parses CSS-style color: `#aabbcc` or `rgb(10, 20, 30)`
fn color<'a>() -> impl Parser<'a, Color> {
    let dec_num = || unsigned_int::<u8>();

    // Trim whitespace around numbers, e.g, rgb( 10, 20 , 30  )
    let num_whitespace = || trim(dec_num());
    let num_comma = || num_whitespace().and(tag(",")).map(|(x, _)| x);
    let values = (num_comma(), num_comma(), num_whitespace()).and();
    let color_rgb = (tag("rgb("), values, tag(")")).and().map(|(_, rgb, _)| rgb);

    let hex_byte = || take(2).map_opt(|x| u8::from_str_radix(x, 16).ok());
    let color_hex = (tag("#"), hex_byte(), hex_byte(), hex_byte())
        .and()
        .map(|(_, r, g, b)| (r, g, b));

    color_rgb.or(color_hex)
}

#[cfg(test)]
mod tests {
    use super::*;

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
