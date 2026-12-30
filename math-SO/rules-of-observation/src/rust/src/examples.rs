//! Small controls for the records used in the text.
fn reduce(s: &str) -> String {
    let mut a = String::new();
    for x in s.chars() {
        match x {
            'C' => continue,
            'A' | 'B' if a.is_empty() || a.ends_with(x) => a.push(x),
            'A' | 'B' => {
                a.pop();
            }
            _ => panic!("Unexpected piece"),
        }
    }
    if a.is_empty() {
        a.push('C');
    }
    a
}

/// Keep detector identity implicit here because every box uses the same q.
pub fn ground() {
    println!("a,b,c,bb,premise,ac_bc,ab_bb,ab_ne_c");
    let keys = ["A", "B", "C", "BB"];
    for mask in 0..16 {
        let q = |x: &str| {
            let value = reduce(x);
            let i = keys.iter().position(|&y| y == value).unwrap();
            (mask >> (3 - i)) & 1
        };
        let a = q("A");
        let b = q("B");
        let c = q("C");
        let bb = q("BB");
        println!(
            "{a},{b},{c},{bb},{},{},{},{}",
            u8::from(a == b),
            u8::from(q("AC") == q("BC")),
            u8::from(q("AB") == bb),
            u8::from(q("AB") != c)
        );
    }
}

pub fn turns() {
    println!("display,required,first,second,first_word,second_word,hit");
    for display in ["00012021", "00100212", "00001001111011", "00100001101111"] {
        let marks = display.as_bytes();
        let n = marks.len();
        let offsets = if n == 8 { vec![1, 2] } else { vec![1, 2, 4] };
        let starts = (0..n).filter(|&i| marks[i] == b'0').collect::<Vec<_>>();
        let row = |a: usize| {
            offsets
                .iter()
                .map(|i| marks[(a + i) % n] as char)
                .collect::<String>()
        };
        for mask in 1..(1 << offsets.len()) {
            let required = offsets
                .iter()
                .enumerate()
                .filter(|(j, _)| mask & (1 << j) != 0)
                .map(|(_, d)| d.to_string())
                .collect::<Vec<_>>()
                .join("+");
            for &i in &starts {
                for &j in &starts {
                    if i >= j {
                        continue;
                    }
                    let ok = offsets.iter().enumerate().all(|(q, d)| {
                        if mask & (1 << q) == 0 {
                            return true;
                        }
                        let (x, y) = (marks[(i + d) % n] - b'0', marks[(j + d) % n] - b'0');
                        if n == 8 {
                            x.min(y) == q as u8 && x.max(y) == q as u8 + 1
                        } else {
                            x != y
                        }
                    });
                    println!(
                        "{display},{required},{i},{j},{},{},{}",
                        row(i),
                        row(j),
                        u8::from(ok)
                    );
                }
            }
        }
    }
}

fn state(menu: usize, side: &str) -> String {
    let rest = reduce(side).replace('C', "");
    match menu {
        1 => rest,
        2 => {
            // Each unmatched A can borrow BB and cancel AB. Remove pairs.
            let mut r = rest.replace('A', "B");
            while r.ends_with("BB") {
                r.truncate(r.len() - 2);
            }
            r
        }
        3 => String::new(),
        _ => unreachable!(),
    }
}

pub fn bags() {
    println!(
        "menu,markers,first,second,return_word,same,home_first,home_second,translated_first,translated_second"
    );
    let mut words = vec![String::new()];
    for n in 1..=3 {
        for a in (0..=n).rev() {
            words.push("A".repeat(a) + &"B".repeat(n - a));
        }
    }
    for menu in 1..=3 {
        for c in [2, 4] {
            let home = |s: &str| u8::from(c == 2 && state(menu, s).is_empty());
            for a in &words {
                for b in &words {
                    // AB is the first available packet on all three sheets.
                    let t = a
                        .chars()
                        .map(|p| if p == 'A' { 'B' } else { 'A' })
                        .collect::<String>();
                    let same = state(menu, a) == state(menu, b);
                    let x = home(&format!("{a}{t}"));
                    let y = home(&format!("{b}{t}"));
                    assert_eq!(x, u8::from(c == 2));
                    assert_eq!(y, u8::from(c == 2 && same));
                    println!(
                        "{menu},{c},{a},{b},{t},{},{},{},{x},{y}",
                        u8::from(same),
                        home(a),
                        home(b)
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn same_word_changed_rules() {
        assert_eq!(state(1, "AA"), "AA");
        assert_eq!(state(2, "AA"), "");
        assert_eq!(state(2, "A"), "B");
        assert_eq!(state(3, "A"), "");
    }
    #[test]
    fn identical_detector_boxes() {
        assert_eq!(reduce("AC"), reduce("A"));
        assert_eq!(reduce("AB"), reduce("C"));
        assert_ne!(reduce("AB"), reduce("BB"));
    }
}
