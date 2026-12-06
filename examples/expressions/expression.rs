use combinators::*;

// Classic BNF form:
// EXPR -> EXPR + TERM
//       | EXPR - TERM
//       | num
// TERM -> TERM * factor
//       | factor
// FACTOR -> num
//        | ( EXPR )
//
// Rewrite to EBNF using many0 to get rid of left recursion:
//
// EXPR -> TERM (+| - TERM)*
// TERM -> FACTOR (*|/ FACTOR)
// FACTOR -> ( EXPR ) / num

pub fn calc<'a>(s: &'a str) -> ParserResult<'a, i32> {
    expr(s)
}

pub fn expr(s: &str) -> ParserResult<'_, i32> {
    let calc = |op, a, b| if op == "+" { a + b } else { a - b };
    let head = term(s)?;
    let (v, rest) = (head.value, head.residual);
    let init = move || v; // many0_fold requires init to be a function, not value
    let res = tag("+")
        .or(tag("-"))
        .and(term)
        .many0_fold(init, |acc, (op, x)| calc(op, acc, x))
        .parse(rest);
    res
}

fn term(s: &str) -> ParserResult<'_, i32> {
    let calc = |op, a, b| if op == "*" { a * b } else { a / b };
    let head = factor(s)?;
    let (v, rest) = (head.value, head.residual);
    let init = move || v; // many0_fold requires init to be a function, not value
    let res = tag("*")
        .or(tag("/"))
        .and(factor)
        .many0_fold(init, |acc, (op, x)| calc(op, acc, x))
        .parse(rest);
    res
}

fn factor(s: &str) -> ParserResult<'_, i32> {
    (tag("("), expr, tag(")"))
        .and()
        .map(|(_, e, _)| e)
        .or(signed_int::<i32>())
        .parse(s)
}

#[cfg(test)]
mod tests {
    use super::*;
    use combinators::*;

    #[test]
    fn test_foo() {
        let res = expr.parse("1");
        assert!(res.is_some());
        assert_eq!(res.unwrap().residual, "");

        let res = expr.parse("1+2");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, 3);
        assert_eq!(res.unwrap().residual, "");

        let res = expr.parse("1+2-4");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, -1);
        assert_eq!(res.unwrap().residual, "");

        let res = expr.parse("2*3");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, 6);
        assert_eq!(res.unwrap().residual, "");

        let res = expr.parse("2*6/4");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, 3);
        assert_eq!(res.unwrap().residual, "");

        let res = expr.parse("2*3+4");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, 10);
        assert_eq!(res.unwrap().residual, "");

        let res = expr.parse("(1+3)");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, 4);
        assert_eq!(res.unwrap().residual, "");

        let res = expr.parse("(1+3)*5");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, 20);
        assert_eq!(res.unwrap().residual, "");

        let res = expr.parse("2*(3+4)-(10-4)/3");
        assert!(res.is_some());
        assert_eq!(res.unwrap().value, 12);
        assert_eq!(res.unwrap().residual, "");
    }
}
