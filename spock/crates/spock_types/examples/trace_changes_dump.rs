//! Experimental export of numbered, change-bearing text rows only.
//! The number is a printed label. A span starts at the payload's byte origin.
use serde_json::{Value, json};
use spock_syntax::{ast::Change, parse_changes};
use std::io::{self, Write};

struct Row<'a> {
    line: usize,
    number: &'a str,
    origin: usize,
    length: usize,
    changes: Vec<Change>,
}

fn rows(text: &str) -> Result<Vec<Row<'_>>, String> {
    u32::try_from(text.len()).map_err(|_| "trace exceeds the span range")?;
    let mut rows = Vec::new();
    let mut offset = 0;
    for (i, raw) in text.split_inclusive('\n').enumerate() {
        let line = i + 1;
        let body = raw.trim_end_matches(['\n', '\r']);
        let trimmed = body.trim_start();
        let start = offset + (body.len() - trimmed.len());
        offset += raw.len();
        let content = trimmed.trim_end();
        if content.is_empty() || content.starts_with("//") {
            continue;
        }
        let digits = content.bytes().take_while(u8::is_ascii_digit).count();
        let (number, rest) = content.split_at(digits);
        if digits == 0 || !rest.starts_with(char::is_whitespace) {
            return Err(format!("line {line}: expected a numbered change row"));
        }
        let payload = rest.trim_start();
        let origin = start + (content.len() - payload.len());
        let changes = parse_changes(payload).map_err(|d| {
            format!("line {line}, byte {}: {}", origin + d.span.lo as usize, d.message)
        })?;
        rows.push(Row { line, number, origin, length: payload.len(), changes });
    }
    if rows.is_empty() {
        return Err("no change rows".into());
    }
    Ok(rows)
}

fn dump(text: &str) -> Result<Value, String> {
    let rows = rows(text)?
        .into_iter()
        .map(|row| {
            json!({
                "line": row.line, "number": row.number, "origin": row.origin,
                "length": row.length, "changes": row.changes,
            })
        })
        .collect::<Vec<_>>();
    Ok(json!({"bytes": text.len(), "rows": rows}))
}

fn main() -> Result<(), String> {
    let mut args = std::env::args_os().skip(1);
    let (Some(path), None) = (args.next(), args.next()) else {
        return Err("usage: trace_changes_dump FILE.trace".into());
    };
    let text = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
    let result = dump(&text)?;
    writeln!(io::stdout().lock(), "{result}").map_err(|e| e.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use spock_syntax::ast::{ExprKind, PathStep};

    #[test]
    fn physical_lines_and_payload_relative_byte_spans() {
        let text = "  // π\r\n\n\t007\u{2003}n = (_, 0)  \r\n2 n.1 = 1";
        let rows = rows(text).unwrap();
        assert_eq!(rows.len(), 2);
        for (row, line, label, payload) in
            [(&rows[0], 3, "007", "n = (_, 0)"), (&rows[1], 4, "2", "n.1 = 1")]
        {
            assert_eq!((row.line, row.number), (line, label));
            assert_eq!(&text[row.origin..row.origin + row.length], payload);
            assert_eq!(row.changes, parse_changes(payload).unwrap());
        }
        let ExprKind::Tuple(items) = &rows[0].changes[0].value.kind else { panic!() };
        assert!(matches!(items[0].kind, ExprKind::Hole));
        assert!(matches!(rows[1].changes[0].path[1], PathStep::Component(1, _)));
    }

    #[test]
    fn wire_preserves_order_nested_commas_and_index_expressions() {
        let payload = "z.2 = _, a[(1, 2)] = (3, _), z.0 = 5";
        let original = parse_changes(payload).unwrap();
        assert_eq!(original.len(), 3);
        assert!(matches!(original[1].path[1], PathStep::Index(_)));
        let wire = dump(&format!("12 {payload}")).unwrap();
        let changes = &wire["rows"][0]["changes"];
        assert_eq!(*changes, serde_json::to_value(&original).unwrap());
        let mut reversed = original.clone();
        reversed.reverse();
        for altered in [&original[..2], reversed.as_slice()] {
            assert_ne!(*changes, serde_json::to_value(altered).unwrap());
            assert!(altered.iter().all(|change| original.contains(change)));
        }
    }

    #[test]
    fn no_partial_result_after_a_bad_row() {
        for bad in ["1", "1 (no change)", "1 next()", "n.0 = 3", "1n = 1", "1 n = (3,"] {
            let input = format!("0 n = (3, 0)\n{bad}\n");
            assert!(dump(&input).is_err(), "{input}");
            assert!(input.lines().next().is_some_and(|line| dump(line).is_ok()));
        }
        assert!(dump(" // empty\n").is_err());
    }
}
