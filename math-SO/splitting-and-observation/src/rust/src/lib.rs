//! Independent control for the article. All size limits are imposed on
//! individual input tokens. Maximal intermediate weight is 32^3 + 32.

const LIMIT: usize = 32;

fn value(word: &str) -> Result<i64, &'static str> {
    if word.is_empty() || word.len() > LIMIT {
        return Err("A row must contain between 1 and 32 letters.");
    }
    word.bytes().try_fold(0, |n, card| match card {
        b'A' => Ok(n + 1),
        b'B' => Ok(n - 1),
        b'C' => Ok(n),
        _ => Err("Only A, B and C are allowed."),
    })
}

fn form(n: i64) -> String {
    match n.cmp(&0) {
        std::cmp::Ordering::Equal => String::from("C"),
        std::cmp::Ordering::Less => "B".repeat((-n) as usize),
        std::cmp::Ordering::Greater => "A".repeat(n as usize),
    }
}

fn lamp(b: bool) -> String {
    String::from(if b { "on" } else { "off" })
}

fn blocks(delta: i64, residual: i64) -> bool {
    // A repeated setting only accepts its anchor. Never take a remainder by zero.
    if delta == 0 {
        residual == 0
    } else {
        residual % (2 * delta) == 0
    }
}

/// Compute an unreduced spelling for comparison separately from the coordinate calculation.
fn spelling(recipe: &str, data: &str) -> String {
    let mut result = String::new();
    for operation in recipe.bytes() {
        if operation == b'C' {
            result.push('C');
        } else {
            for input in data.bytes() {
                result.push(match (operation, input) {
                    (_, b'C') => 'C',
                    (a, b) if a == b => 'A',
                    _ => 'B',
                });
            }
        }
    }
    result
}

/// Evaluate one reader request. Signs are used only in this independent control.
pub fn request(line: &str) -> Result<String, &'static str> {
    let mut fields = line.split_whitespace();
    let command = fields.next().ok_or("Empty request.")?;
    let tokens: Vec<_> = fields.take(5).collect();
    let coordinates: Vec<_> = tokens.iter().map(|s| value(s)).collect::<Result<_, _>>()?;
    let parts = match (command, coordinates.as_slice()) {
        ("row", &[n]) => vec![form(n), form(-n), lamp(n == 0), lamp(n % 2 != 0)],
        ("copy", &[p, x]) => vec![form(p * x), spelling(tokens[0], tokens[1])],
        ("trial", &[d, x, y, z]) => {
            let inner = x * y;
            let product = d * inner;
            let final_value = product + z;
            vec![
                form(inner),
                form(product),
                form(final_value),
                lamp(final_value == 0),
                lamp(final_value % 2 != 0),
            ]
        }
        ("pair", &[u, v, w]) => {
            let delta = v - u;
            let residual = w - u;
            let omitted = u + 1;
            vec![
                form(delta),
                form(2 * delta),
                form(residual),
                String::from(if delta.abs() == 1 { "yes" } else { "no" }),
                lamp(blocks(delta, residual)),
                form(omitted),
                lamp(blocks(delta, omitted + 1 - u)),
                lamp(blocks(delta, omitted - 1 - u)),
            ]
        }
        _ => return Err("Expected row W, copy P X, trial D X Y Z or pair U V W."),
    };
    Ok(parts.join("\t"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn original_changed_and_degenerate() {
        assert_eq!(request("row CC").unwrap(), "C\tC\ton\toff");
        assert_eq!(request("copy BAA BB").unwrap(), "BB\tAABBBB");
        assert_eq!(request("copy BAB BB").unwrap(), "AA\tAABBAA");
        assert_eq!(request("trial B BAA BB BB").unwrap(), "BB\tAA\tC\ton\toff");
        assert_eq!(
            request("trial A BAA BB BB").unwrap(),
            "BB\tBB\tBBBB\toff\toff"
        );
        assert_eq!(request("trial C A A A").unwrap(), "A\tC\tA\toff\ton");
        assert_eq!(
            request("pair C AA AAAA").unwrap(),
            "AA\tAAAA\tAAAA\tno\ton\tA\toff\ton"
        );
        assert_eq!(
            request("pair B BA B").unwrap(),
            "A\tAA\tC\tyes\ton\tC\ton\ton"
        );
        assert_eq!(
            request("pair A AC A").unwrap(),
            "C\tC\tC\tno\ton\tAA\toff\ton"
        );
    }

    #[test]
    fn all_selected_samples_tie() {
        for u in -12..=12 {
            for v in -12..=12 {
                for x in -29..=29 {
                    for setting in [u, v] {
                        assert_eq!(
                            blocks(v - u, setting + x - u),
                            blocks(v - u, setting - x - u)
                        );
                    }
                }
                assert_eq!(blocks(v - u, 2), (v - u).abs() == 1);
                assert!(blocks(v - u, 0));
            }
        }
    }

    #[test]
    fn maximal_input_stays_exact() {
        let p = "B".repeat(LIMIT);
        let out = request(&format!("trial {p} {p} {p} {p}")).unwrap();
        let parts: Vec<_> = out.split('\t').collect();
        assert_eq!(parts[0].len(), LIMIT * LIMIT);
        assert_eq!(parts[2], "B".repeat(LIMIT.pow(3) + LIMIT));
        assert!(request(&format!("row {p}B")).is_err());
    }

    #[test]
    fn rejects_invalid_requests() {
        for test in [
            "",
            "row",
            "row c",
            "row ACX",
            "row Α",
            "copy AA",
            "trial A A C",
            "pair A B C A",
            "row B A",
            "bad C",
        ] {
            assert!(request(test).is_err());
        }
    }
}
