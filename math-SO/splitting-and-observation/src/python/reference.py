"""Reproduce the examples using cards, simultaneous copies and finite search.

Run without arguments for the examples. The stream interface accepts one
space-separated request per line and writes one tab-separated reply per line.
No signed values are assigned to any row in this implementation.
"""
from __future__ import annotations

import argparse
from collections.abc import Callable, Iterable, Iterator
from dataclasses import dataclass
import sys

TABLE = str.maketrans("ABC", "BAC")
LIMIT = 32  # Bound on individual *written CLI inputs*, never on intermediate rows.


def check(word: str) -> str:
    if not word or any(card not in "ABC" for card in word):
        raise ValueError("Write a nonempty row using only A, B and C.")
    return word


def mirror(word: str) -> str:
    return check(word).translate(TABLE)


def scan(word: str, start: str = "C", trace: list[str] | None = None) -> str:
    """Read a word from a specified form. Every prefix can be inspected."""
    check(word)
    check(start)
    if start != "C" and ("C" in start or len(set(start)) != 1):
        raise ValueError("The starting row must already be reduced.")
    stack = list(start) if start != "C" else []
    if trace is not None:
        trace.append(start)
    for card in word:
        if card != "C":
            if stack and stack[-1] != card:
                stack.pop()
            else:
                stack.append(card)
        if trace is not None:
            trace.append("".join(stack) or "C")
    return "".join(stack) or "C"


def raw(recipe: str, word: str) -> tuple[str, ...]:
    """Each original letter acts once. Letters in the copies are never re-read."""
    copies = {"A": check(word), "B": mirror(word), "C": "C"}
    return tuple(copies[letter] for letter in check(recipe))


def act(recipe: str, word: str) -> str:
    code, data = scan(recipe), scan(word)
    if code == "C" or data == "C":
        return "C"
    return "".join(raw(code, data))


def steps(word: str) -> Iterator[str]:
    """The orbit of the zero device under the operation of adjoining its input."""
    check(word)
    current = "C"
    while True:
        yield current
        current = scan(word, start=current)


def zero(word: str) -> bool:
    return scan(word) == "C"


def toggle(word: str) -> bool:
    on = False
    for card in check(word):
        if card != "C":
            on = not on
    return on


@dataclass(frozen=True)
class Trial:
    inner: str
    product: str
    offered: str
    answer: bool


def trial(d: str, x: str, y: str, side: str,
          detector: Callable[[str], bool] = zero) -> Trial:
    """Simulation views include internal forms. Only answer leaves a sealed box."""
    code, left, right = scan(d), scan(x), scan(y)
    check(side)
    inner = act(left, right)
    product = "C" if code == "C" or inner == "C" else act(code, inner)
    offered = scan(side, start=product)
    answer = detector(offered)
    if type(answer) is not bool:
        raise ValueError("Expect a total two-answer detector for this simulation.")
    return Trial(inner, product, offered, answer)


def difference(u: str, v: str) -> str:
    return scan(check(v) + mirror(u))


def sufficient(u: str, v: str) -> bool:
    return difference(u, v) in ("A", "B")


def prefixes(result: str) -> Iterable[str]:
    yield "C"
    if result != "C":
        for end in range(1, len(result) + 1):
            part = result[:end]
            yield part
            yield mirror(part)


def screen(u: str, v: str, w: str, trace: list[tuple[str, str]] | None = None) -> bool:
    """Use the same anchored detector for all queries, including omitted sides."""
    d = difference(u, v)
    k, r = scan(d + d), difference(u, w)
    for p in prefixes(r):
        candidate = act(k, p)
        if trace is not None:
            trace.append((p, candidate))
        if candidate == r:
            return True
        if k == "C":
            break
    return False


def compare(u: str, v: str, side: str, x: str = "A", y: str = "A") -> tuple[bool, bool]:
    def detector(word: str) -> bool:
        return screen(u, v, word)
    return (trial("A", x, y, side, detector).answer,
            trial("B", x, y, side, detector).answer)


def bit(value: bool) -> str:
    return "on" if value else "off"


def request(line: str) -> str:
    # Python splits on four additional ASCII control characters that are
    # outside the Unicode White_Space separators used by the Rust stream.
    if any(ch in "\x1c\x1d\x1e\x1f" for ch in line):
        raise ValueError("Invalid field separator.")
    fields = line.split()
    if not fields:
        raise ValueError("Empty request.")
    name, *words = fields
    if len(words) != {"row": 1, "copy": 2, "trial": 4, "pair": 3}.get(name):
        raise ValueError("Expected row W, copy P X, trial D X Y Z or pair U V W.")
    for word in words:
        if len(word) > LIMIT:
            raise ValueError("A command-line row may contain at most 32 letters.")
        check(word)
    if name == "row":
        s = scan(words[0])
        result = (s, mirror(s), bit(zero(s)), bit(toggle(s)))
    elif name == "copy":
        result = (act(*words), "".join(raw(*words)))
    elif name == "trial":
        answer = trial(*words)
        result = (answer.inner, answer.product, answer.offered, bit(answer.answer),
                  bit(toggle(answer.offered)))
    else:
        u, v, w = words
        d = difference(u, v)
        side = scan(u + "A")
        l, r = compare(u, v, side)
        result = (d, scan(d + d), difference(u, w), "yes" if sufficient(u, v) else "no",
                  bit(screen(u, v, w)), side, bit(l), bit(r))
    return "\t".join(result)


def examples() -> None:
    from itertools import islice
    rows: list[str] = []
    scan("BCABA", "AA", rows)
    assert rows == ["AA", "A", "A", "AA", "A", "AA"]
    assert all(scan(word) == "C" for word in ("CC", "ABC", "AB", "C"))
    assert raw("BAA", "BB") == ("AA", "BB", "BB")
    assert act("BAA", "BB") == "BB" and act("BAB", "BB") == "AA"
    assert trial("C", "A", "A", "A") == Trial("A", "C", "A", False)
    assert trial("B", "BAA", "BB", "BB") == Trial("BB", "AA", "C", True)
    assert trial("A", "BAA", "BB", "BB") == Trial("BB", "BB", "BBBB", False)
    assert not any(sufficient(u, v) for u, v in [("C", "AA"), ("C", "AAAAA"), ("AA", "AAAAA")])
    assert scan("AAAAA" + mirror("AA" + "AA")) == "A"
    assert compare("C", "AA", "C") == compare("C", "AA", "AA") == (False, False)
    assert compare("C", "AA", "A") == compare("BB", "A", "B") == (False, True)
    assert compare("AA", "AAAAA", "AAA") == (False, True)
    assert compare("AAA", "B", "AA") == (True, False)
    print("Trade    CC → ABC → AB → C")
    print("Scan     " + " → ".join(rows))
    print("Steps    " + " → ".join(islice(steps("BB"), 4)))
    print("Copies   " + " | ".join(raw("BAA", "BB")) + " → " + act("BAA", "BB"))
    for line in ("trial B BAA BB BB", "trial A BAA BB BB", "trial C A A A",
                 "pair C AA AAAA", "pair C A C", "pair AA AAAAA AAAA"):
        print(f"{line:<21}" + request(line).replace("\t", "  "))
    print("Hand examples and changed cases agree.")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stream", action="store_true", help="read the batch format from standard input")
    parser.add_argument("fields", nargs="*")
    args = parser.parse_args()
    if args.stream and args.fields:
        parser.error("Send batch requests on standard input alone.")
    try:
        if args.stream:
            for line in sys.stdin:
                print(request(line))
        elif args.fields:
            print(request(" ".join(args.fields)))
        else:
            examples()
    except ValueError as error:
        print(str(error), file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
