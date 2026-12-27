"""From the directory of the PDFs, run python3 -IB src/python/reference.py."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod
import os
from pathlib import Path
from random import Random
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from lattice import cap, check_chain, jumps, unit
from layers import checked_table, check_transcripts, primes, reconstruct

CASES = [(1, 1, 1, 0, 0), (8, 2, 10, 4, 6), (16, 1, 16, 6, 10),
         (45, 1, 45, 14, 21), (256, 2, 402, 54, 70)]


def join(fields):
    return ','.join(map(str, fields))


def test_chains(records, expected):
    count = steps = 0

    def add(p, q, ds, rows, cols):
        nonlocal count, steps
        trace, scalars, t = check_chain(p, q, ds, rows, cols)
        count += 1
        steps += len(trace)
        records.append(' '.join(['J', str(count), str(p), str(q), join(ds), rows, *map(join, cols)]))
        expected.append(f'J {count} |' + join(f'{i}:{g}' for i, g in trace))
        return [index for index, _ in trace], scalars, t

    assert [cap(1, 1), cap(1, 2), cap(2, 2), cap(1, 3)] == [16, 45, 256, 89]
    for rows in product('0UWV', repeat=2):
        for a, b, c, d in product(range(2), repeat=4):
            add(1, 1, [4], ''.join(rows), [(a, b), (c, d), (1, 0), (0, 1)])
    assert count == 256
    rng = Random(20261227)
    for h in range(180):
        p, q = rng.choice([(1, 1), (2, 1), (1, 2), (2, 2), (1, 3), (3, 1)])
        ds = rng.choice([[4, 1], [2, 2], [12, 3], [8, 4]]) if min(p, q) == 2 else [rng.randrange(1, 48)]
        m = rng.randrange(1, 4)
        rows = ''.join(rng.choices('0UWV', k=m))
        prefix = [tuple(rng.randint(-3, 3) for _ in rows) for _ in range(3)]
        if h % 5 == 0:
            prefix[1] = prefix[0]
        add(p, q, ds, rows, prefix + [unit(m, j) for j in range(m)])
    for d in (1, 4, 16, 17):
        assert add(1, 1, [d], 'UW', [(1, 1)])[0] == [d]
        assert add(1, 1, [d], 'UW', [(1, 1), (1, 0)])[0] == [d, 1]
        assert add(1, 1, [d], 'UW', [(1, 0), (1, 1)])[0] == [1, 1]
    for d in (17, 45, 46):
        assert add(1, 2, [d], 'UW', [(1, 1)])[0] == [d]
    assert add(1, 1, [4], '0', [(2,), (3,)])[0] == [4, 1]
    assert add(1, 1, [4], 'V', [])[0] == []
    for ds in ([4, 1], [2, 2], [12, 3], [7744, 4, 1, 1]):
        for m in (0, 1, 2, 3, 4, 8, 11, 16):
            indices = add(len(ds), len(ds), ds, 'UW0', [(1, 1, m), (0, 0, 1)])[0]
            killed = prod(gcd(d, m) for d in ds)
            assert indices == [killed, prod(ds) // killed]
    for ds, first in (([4, 1], 2), ([2, 2], 4)):
        indices, scalars, t = add(2, 2, ds, 'UW0', [(1, 1, 2), (2, -1, 1)])
        assert scalars == (3, 3, 3, 5)
        assert indices == [first, 324 // first]
        assert t == [[Q(1, 10), Q(2, 5)], [Q(1, 6), Q(1, 3)], [Q(11, 15), Q(4, 15)]]
        print(f'Signed columns, factors {ds}, indices {indices}, product {prod(indices)}.')
    try:
        jumps(1, 1, [4], 'UW', [(1, 0)])
    except ValueError as err:
        assert str(err) == 'incomplete list'
    else:
        raise AssertionError('accepted an incomplete array')
    print(f'{count} chains including 256 binary prefixes and 180 signed samples, {steps} steps.')
    print('Checked two dual bases, volumes, gains, transport, exact price and signed slack.')


def test_queries(records, expected):
    pairs = groups = 0
    for b, r, size, adaptive, fixed in CASES:
        records.append(f'P {b} {r}')
        for ds, row, trace, forced in checked_table(b, r, size, adaptive, fixed):
            head = f'P {b} {r} {join(ds)} '
            expected.append('|'.join((head, join(row.values()), join(trace), join(forced))))
            groups += 1
        pairs += size * (size - 1)
        print(f'B={b}, r={r}. Profiles {size}, adaptive maximum {adaptive}, fixed count {fixed}.')
    assert pairs == 163512 and groups == 474
    print(f'{pairs} ordered comparisons, {groups} least certificates.')
    total, accepted, unique = check_transcripts()
    print(f'Partial replies at B=8, r=2. Streams {total}, feasible {accepted}, unique {unique}.')

def test_limits(records, expected):
    def fill(name, m, r, preset):
        trial = [max(1, x) for x in preset] + [1] * m
        widths = [x for i, x in enumerate(trial, 1) if sum(trial[:i]) <= m]
        assert sum(widths) == m and all(1 <= x <= r for x in widths)
        assert all(x >= y for x, y in zip(widths, widths[1:]))
        records.append(f"F {name} {m} {r} {join(preset) or '-'}")
        expected.append(f"F {name} |{join(widths)}")
        return widths

    def increase(name, d, limit, prime):
        j = max(k for k in range(limit.bit_length() + 1) if d * prime**k <= limit)
        order = d * prime**j
        assert order <= limit < order * prime
        records.append(f'E {name} {d} {limit} {prime}')
        expected.append(f'E {name} |{j},{order}')
        return j, order

    for n in range(4, 61, 4):
        # c(2,1)=c(2,2)=1/4, L(2)=1, s=log(4). The floor comparisons are exact.
        prime = next(p for p in primes(2 * n) if p > n)
        j, order = increase(str(n), 2**n, 4**n, prime)
        widths = fill('b' + str(n), n, n//2, [n//4, n//4, 0])
        extras = fill('m' + str(n), j, n//2, [])
        cells = [(p, p**k) for p, profile in [(2, widths), (prime, extras)]
                 for k in range(1, len(profile) + 1)]
        ds = reconstruct(cells, dict(zip([u for _, u in cells], widths + extras)), n//2)
        assert order == prod(ds) and order * (2*n) > 4**n
        assert cap(n//2, n//2) == 4**n
        if n == 8:
            assert (prime, j, order) == (11, 2, 30976)
            assert ds == (7744, 4, 1, 1)
            print('Mixed loss at rank eight. Binary', widths, 'at eleven', extras, 'factors', ds)
        assert fill('h' + str(n), 2*n, n//2, []) == [1] * (2*n)
    assert increase('shared', 11, 65536, 11) == (3, 14641)
    assert fill('shared', 4, 4, [1]) == [1, 1, 1, 1]
    assert increase('exact', 4, 100, 5) == (2, 100)
    assert fill('zero', 0, 1, [0]) == []
    print('Checked 15 equal-rank pairs, a shared prime, exact endpoint and zero length.')


def compare(actual, expected):
    missing = Counter(expected) - Counter(actual)
    extra = Counter(actual) - Counter(expected)
    if missing or extra:
        raise ValueError(f'Row mismatch. First missing {next(iter(missing), None)!r}, '
                         f'first extra {next(iter(extra), None)!r}.')


def cross_check(target):
    records, expected = [], []
    test_chains(records, expected)
    test_queries(records, expected)
    test_limits(records, expected)
    subprocess.run(['cargo', 'build', '--quiet', '--locked', '--offline', '--release',
                    '--target-dir', str(target)], cwd=HERE.parent/'rust', check=True)
    exe = target/'release'/'smith-entropy-controls'

    def run(data):
        return subprocess.run([str(exe)], input=data + '\n', text=True, capture_output=True)

    task = run('\n'.join(records))
    if task.returncode or task.stderr:
        raise RuntimeError(task.stderr or task.returncode)
    actual = task.stdout.splitlines()
    folder = os.environ.get('SHTUKA_RUN')
    if folder:
        for key, rows in [('requests', records), ('reference', expected), ('native', actual)]:
            with (Path(folder)/(key + '.txt')).open('x') as sink:
                sink.write('\n'.join(sorted(rows) if key != 'requests' else rows) + '\n')
    compare(actual, expected)
    for mutant in (actual[:-1], actual + actual[:1], [actual[0] + '0', *actual[1:]]):
        try:
            compare(mutant, expected)
        except ValueError:
            pass
        else:
            raise AssertionError('row corruption went undetected')
    bad = [('J bad 1 1 4 UW 1,0', 'incomplete list'), ('J bad 2 2 3,2 V', 'dimensions or factors'),
           ('J bad 1 1 4 UW 1', 'coefficient'), ('P 257 2', 'table range'),
           ('F bad 2 2 2,1', 'overdrawn length'), ('F bad 4 2 1,2', 'invalid layer shape'),
           ('E bad 11 10 13', 'invalid multiplier'),
           (f'J oversized {2*sys.maxsize+1} 1 1 V', 'dimensions or factors')]
    for line, reason in bad:
        result = run(line)
        assert result.returncode == 2 and not result.stdout and reason in result.stderr, line
    print(f'Rust and Python agree on {len(actual)} rows from {len(records)} requests.')
    print(f'Rejected three altered outputs and {len(bad)} invalid requests.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so all assertions are checked.')
    with TemporaryDirectory(prefix='smith-entropy-') as tmp:
        target = Path(os.environ.get('CARGO_TARGET_DIR', tmp)).resolve()
        if (HERE.parents[1] == target or HERE.parents[1] in target.parents):
            raise SystemExit('Use a Cargo directory outside the article.')
        cross_check(target)
