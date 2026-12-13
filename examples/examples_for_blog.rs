use combinators::*;

fn example_and() {
    println!("and");
    let mut parser = take_while1(|c| c.is_alphabetic()) // Берет последовательность букв
        .and(tag("=")) // Затем берет строку "="
        .and(take_while1(|c| c.is_digit(10))); // Затем берет последовательность цифр
    let res = parser.parse("foo=1");
    println!("{:?}", res);
}

fn example_or() {
    println!("or");
    let mut parser =
        take_while1(|c| c.is_alphabetic()) // Берет слово
            .and(tag("=")) // Затем берет строку "="
            .and(take_while1(|c| c.is_digit(10)).or(take_while1(|c| c.is_alphabetic())));
    // Затем берет число или слово
    let res = parser.parse("foo=1");
    println!("{:?}", res);
    let res = parser.parse("foo=bar");
    println!("{:?}", res);
}

fn example_map() {
    println!("map");
    let mut parser = take_while0(|c| c.is_alphabetic()).map(|s| s.to_lowercase());
    let res = parser.parse("ПрИвЕтИк 2007");
    println!("{:?}", res);
}

fn example_map_opt() {
    println!("map_op");
    let mut parser = take_while1(|c| c.is_digit(10)).map_opt(|s| u32::from_str_radix(s, 10).ok());
    let res = parser.parse("123 hello");
    println!("{:?}", res);
}

fn example_and_then() {
    println!("end_then");
    let mut parser = unsigned_int::<u32>()
        .and(tag(":"))
        .and_then(|(n, _)| take(n as usize));
    let res = parser.parse("5:hellowtf");
    println!("{:?}", res);
}

fn example_many() {
    println!("many");
    // Парсер k=v
    let kv = || {
        (
            take_while1(|c| c.is_alphabetic()), // Берет слово
            tag("="),                           // Затем "="
            unsigned_int::<u32>(),              // Затем число
        )
            .and()
            .map(|(k, _, v)| (k, v))
    };

    let parser = || {
        kv() // Берем первую пару key=value
            .and(
                tag(",")
                    .and(kv())
                    .map(|(_, kv)| kv) // Вторая пара с разделителем ",key=value"
                    .many0(), // Повторяем
            )
            .map(|(head, tail)| {
                // Склеиваем в один вектор
                let mut v = vec![head];
                v.extend(tail);
                v
            })
    };

    let res = parser().parse("foo=1,bar=2,baz=3");
    println!("{:?}", res);
}

fn main() {
    example_and();
    example_or();
    example_map();
    example_map_opt();
    example_and_then();
    example_many();
}
