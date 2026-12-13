# Simple Parser Combinators

Play around with homemade parser combinators. See the real parser combinators libraries: [Nom](https://github.com/rust-bakery/nom), [Combine](https://github.com/Marwes/combine), [Parsec](https://hackage.haskell.org/package/parsec).

## What is parser combinators?
Parser combinators are a functional programming technique for constructing parsers by combining small, reusable parsing functions into more complex parsers.

Key concepts:
- parser - a function that accepts an input (e.g. a string) and return a result if parsing successful
- combinator - high-order function which combines multiple parsers into a new more complex parser

Examples of combinators:
- combine two parsers sequentially
- try parser alternatively
- repeat parser multiple times
- ...

Parser combinators can parse LL(1) grammar. However, as far I understand, it can parse not-LL grammar but with exponential time and possibility to fall into a infinite recursion.

## Documentation
This project contains several basic parsers, combinators along with several examples. It created just for fun and study purposes. All parsers works only with strings `&str`.

Every parser implements the `Parser` trait:
```rs
pub trait Parser<'a, T>: Sized {
    fn parse(&mut self, s: &'a str) -> ParserResult<'a, T>;

    // combinators: and, or, map, many0, ...
}

/// Result of the parsing
/// Some - parsing successful
/// None - parsing failed
pub type ParserResult<'a, T> = Option<Parsed<'a, T>>;

/// Result of the parsing
/// `value`    - parsed value
/// `residual` - rest of the string not parsed
pub struct Parsed<'a, T> {
    pub value: T,
    pub residual: &'a str,
}
```

Parser accepts input string `&str` and returns either `None` if parsing fails or parsing result with residual string. The trait is implemented for every closure `FnMut(&'a str) -> ParserResult<'a, T>`, so a parser may be written by hand as a plain closure.

Basic parsers are functions which return `impl Parser`:
```rs
fn tag<'a, 'b>(tag: &'b str) -> impl Parser<'a, &'a str> + 'b;
```

Combinators are methods of the `Parser` trait. They consume the parser and return a new one, so they are chained:
```rs
let parser = tag("abc").and(tag("def")).map(|(a, b)| a.len() + b.len());
let res = parser.parse("abcdefghi"); // Some(Parsed { value: 6, residual: "ghi" })
```

### List of parsers

Basic parsers
| parser | usage | input | output | comment |
|---|---|---|---|---|
| id | `id()` | `"abc"` | `Some((), "abc")` | Always succeeds, consumes nothing
| tag | `tag("abc")` | `"abcdef"` | `Some("abc", "def")` | Matches specific prefix
| take | `take(3)` | `"abcdef"` | `Some("abc", "def")` | Takes first n characters from string
| take_while0 | `take_while0(\|c\| c.is_numeric())` | `"123abc"` | `Some("123", "abc")` | Takes first characters while predicate is true. Always succeeds, the result may be an empty string
| take_while1 | `take_while1(\|c\| c.is_numeric())` | `"123abc"` | `Some("123", "abc")` | Same as `take_while0`, but fails if nothing was taken
| whitespace | `whitespace()` | `"   abc"` | `Some((), "abc")` | Consumes any whitespace from the beginning of the string. Always succeeds
| trim | `trim(tag("abc"))` | `"  abc  def"` | `Some("abc", "def")` | Ignores whitespace around the parser
| from_str | `from_str::<u32>()` | `"123"` | `Some(123, "")` | Wraps `str::parse()`, parses the *entire* string

Numeric parsers
| parser | usage | input | output | comment |
|---|---|---|---|---|
| digits | `digits()` | `"123abc"` | `Some("123", "abc")` | Parses decimal digits (at least one), returns string
| digits_radix | `digits_radix(16)` | `"ff!"` | `Some("ff", "!")` | Parses digits of arbitrary radix (at least one), returns string
| unsigned_int | `unsigned_int::<u32>()` | `"123abc"` | `Some(123, "abc")` | Parses unsigned integer value
| signed_int | `signed_int::<i32>()` | `"-123abc"` | `Some(-123, "abc")` | Parses signed integer value

### List of combinators

Combine multiple parsers
| combinator | usage | input | output | comment |
|---|---|---|---|---|
| and | `tag("abc").and(tag("def"))` | `"abcdefghi"` | `Some(("abc", "def"), "ghi")` | Parses two subsequent expressions
| and (tuple) | `(tag("abc"), tag("def"), tag("ghi")).and()` | `"abcdefghijkl"` | `Some(("abc", "def", "ghi"), "jkl")` | Parses several subsequent expressions. Implemented for tuples of 2, 3 and 4 parsers, parsers may have different types
| or | `tag("abc").or(tag("123"))` | `"abcdef"` | `Some("abc", "def")` | Tries first parser, if it fails, tries the second one
| and_then | `digits().and_then(\|n\| take(n.len()))` | `"3abc"` | `Some("abc", "")` | Chooses the next parser based on the result of the previous one (monadic bind)

Repeat a parser
| combinator | usage | input | output | comment |
|---|---|---|---|---|
| many0 | `tag("ab").many0()` | `"ababc"` | `Some(vec!["ab", "ab"], "c")` | Repeats parser 0 or more times (like `*` in RegEx). Always succeeds
| many1 | `tag("ab").many1()` | `"ababc"` | `Some(vec!["ab", "ab"], "c")` | Repeats parser 1 or more times (like `+` in RegEx)
| many0_fold | `tag("ab").many0_fold(\|\| 0, \|acc, _\| acc + 1)` | `"ababc"` | `Some(2, "c")` | Like `many0`, but folds results into a single value instead of collecting `Vec`. `init` is a function which creates initial value
| many1_fold | `tag("ab").many1_fold(\|\| 0, \|acc, _\| acc + 1)` | `"ababc"` | `Some(2, "c")` | Like `many1`, but folds results
| opt | `tag("abc").opt()` | `"def"` | `Some(None, "def")` | Parses 0 or 1 times: turns failure into `None`. Always succeeds

`many*` stops as soon as the parser succeeds without consuming any input, otherwise it would loop forever.

Processing parser's result
| combinator | usage | input | output | comment |
|---|---|---|---|---|
| map | `digits().map(\|x\| x.len())` | `"123abc"` | `Some(3, "abc")` | Maps parser result by applying function `T -> U`
| map_opt | `digits().map_opt(\|x\| x.parse::<u32>().ok())` | `"123abc"` | `Some(123, "abc")` | Maps parser result by applying function `T -> Option<U>`. Fails if function returns `None`
| map_parse | `digits().map_parse(from_str::<u32>())` | `"123abc"` | `Some(123, "abc")` | Maps parser result by parsing it with a nested parser. Nested parser must consume the entire value
| recognize | `digits().and(tag("-")).recognize()` | `"123-abc"` | `Some("123-", "abc")` | Returns the slice of input consumed by the parser instead of the parsed value
| peek | `tag("abc").peek()` | `"abcdef"` | `Some("abc", "abcdef")` | "Look ahead": parses, but does not consume the input

## Examples

### Parse color

[Example: color](https://github.com/aemarkov/combinators/blob/master/examples/color.rs)

Let's break down how to use this library with a simple example: parsing a color, like `#aabbcc` or `rgb(10, 20, 30)`.

Run the example:
```
$ cargo run --example color '#ff0000'
Color: (255, 0, 0)
$ cargo run --example color 'rgb(15, 150, 200)'
Color: (15, 150, 200)
```

Implement HEX parser.

First, we need to parse a hex byte from string: take 2 characters and try to parse them into an `u8` integer. We use `take(2)` to take characters and `map_opt` to map `&str` to `u8` by applying function `&str -> Option<u8>`.
```rs
let hex_byte = || take(2).map_opt(|x| u8::from_str_radix(x, 16).ok());
```

Next, we need to take `#` following by three hex values. We actively use composition to build parser from smaller parts: a tuple of parsers with `.and()` parses all of them subsequently, and `map` drops the `#` and builds the color:
```rs
let color_hex = (tag("#"), hex_byte(), hex_byte(), hex_byte())
    .and()
    .map(|(_, r, g, b)| (r, g, b));
```

Implement RGB parser in a same way. Numbers may be surrounded by spaces, so we wrap them with `trim`. Each of the first two numbers is followed by a comma:
```rs
let dec_num = || unsigned_int::<u8>();

// Trim whitespace around numbers, e.g, rgb( 10, 20 , 30  )
let num_whitespace = || trim(dec_num());
let num_comma = || num_whitespace().and(tag(",")).map(|(x, _)| x);
let values = (num_comma(), num_comma(), num_whitespace()).and();
let color_rgb = (tag("rgb("), values, tag(")")).and().map(|(_, rgb, _)| rgb);
```

And finally, we can combine both HEX and RGB parsers into a single one using `or`:
```rs
type Color = (u8, u8, u8);

fn color<'a>() -> impl Parser<'a, Color> {
    // ... hex and rgb parsers
    color_rgb.or(color_hex)
}
```

### Parse arithmetic expression

[Example: expressions](https://github.com/aemarkov/combinators/tree/master/examples/expressions)

Let try a more complex example. We are going to parse and calculate simple arithmetic expressions like `2*(3-1)`. Expression consist of integer numbers, parentheses (`()`) and operations (`+-*/`).

Grammar to parse simple arithmetic expressions with operators priority [1, §2.2.5]. This is a LR-grammar and it's not suitable for top-down parsing because it contains left recursion.
```
EXPR    -> EXPR + TERM
        |  EXPR - TERM
        |  TERM

TERM    -> TERM * FACTOR
        |  TERM / FACTOR
        |  FACTOR

FACTOR  -> num
        | ( EXPR )
```

Rewrite this grammar to get rid of left recursion [1, §4.1.2]. We use the repetition (`many0`) of EBNF instead of the additional `EXPR'` and `TERM'` rules:
```
EXPR    -> TERM ((+ | -) TERM)*
TERM    -> FACTOR ((* | /) FACTOR)*
FACTOR  -> num
        |  ( EXPR )
```

Each rule is a function. They are mutually recursive, so they are plain functions `&str -> ParserResult` (any such function is a parser) rather than `impl Parser` builders. `FACTOR` is either an expression in parentheses or a number:
```rs
fn factor(s: &str) -> ParserResult<'_, i32> {
    (tag("("), expr, tag(")"))
        .and()
        .map(|(_, e, _)| e)
        .or(signed_int::<i32>())
        .parse(s)
}
```

`TERM` parses the first factor and then folds all `(* | /) FACTOR` pairs into a result with `many0_fold`; `EXPR` works the same way with `TERM` and `+`/`-`:
```rs
fn term(s: &str) -> ParserResult<'_, i32> {
    let calc = |op, a, b| if op == "*" { a * b } else { a / b };
    let head = factor(s)?;
    let (v, rest) = (head.value, head.residual);
    let init = move || v; // many0_fold requires init to be a function, not value
    tag("*")
        .or(tag("/"))
        .and(factor)
        .many0_fold(init, |acc, (op, x)| calc(op, acc, x))
        .parse(rest)
}
```

The example calculates the expression and prints the result. Spaces in expression are not allowed.

Run example
```
$ cargo run --example expressions '1-3*(5+3)'
-23
```

# References
1. Aho, A. V. (2007). Compilers: Principles, Techniques, & Tools. Pearson. 2nd Edition.
