"""Exact finite constructions for the article, using only Python's standard library."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import exp, isfinite, isqrt, sqrt
from pathlib import Path
import subprocess
from typing import NamedTuple


def rational(x):
    if type(x) not in (F, int, float) or (type(x) is float and not isfinite(x)):
        raise ValueError("Use finite real readings, preferably fractions.")
    return F(x)


def positive(n):
    if type(n) is not int or n < 1:
        raise ValueError("A positive integer is required.")
    return n


def contacts(end, n):
    """Consecutive retained slopes, chord bases and equal-cut lower certificates."""
    s = rational(end)
    if not 0 < s <= F(1, 2):
        raise ValueError("The final contact abscissa must be in (0, 1/2].")
    step = s / positive(n)
    p = m = F(0)
    rows = []
    for _ in range(n):
        q = p + step
        left = p*p - (p-q*q)*m
        m = (q*q-p*p+(p-q*q)*m)/(q-p*p)
        d = q*q-(q-q*q)*m
        rows.append((m, left, d))
        p = q
    return rows


def sweep(a):
    """Brute force, using only the original entries of each row."""
    return [[max([row[i]] + [
        ((r-i)*row[l] + (i-l)*row[r]) / (r-l)
        for l in range(i) for r in range(i+1, len(row))])
        for i in range(len(row))] for row in a]


def transpose(a):
    return [list(col) for col in zip(*a)]


def initial(k, data):
    positive(k)
    if len(data) != k+1:
        raise ValueError("Expected k + 1 readings.")
    gap = [F(i, k) - rational(d) for i, d in enumerate(data)]
    def value(x, y):
        i, j = sorted((x, y))
        return min(F(i, k), F(j, k)-max(gap[i:j+1]))
    return [[value(i, j) for i in range(k+1)] for j in range(k+1)]


def at(table, x, y):
    """Bilinear interpolation, x along each row. The right edge uses the last cell."""
    x, y = rational(x), rational(y)
    k = positive(len(table)-1)
    if not (0 <= x <= 1 and 0 <= y <= 1) or any(len(r) != k+1 for r in table):
        raise ValueError("Use a square table and coordinates in [0,1].")
    def line(row, u):
        i = min(int(u*k), k-1)
        return row[i]+(u*k-i)*(row[i+1]-row[i])
    return line([line(row, x) for row in table], y)


def defect(a):
    return max(b-x for r,s in zip(a, sweep(a)) for x,b in zip(r,s))


def upper_root(v):
    """Exact on rational squares, otherwise rounded upwards to twelve decimals."""
    a, b = isqrt(v.numerator), isqrt(v.denominator)
    if a*a == v.numerator and b*b == v.denominator:
        return F(a, b)
    m = 10**12
    return F(isqrt(m*m*v.numerator // v.denominator)+1, m)


class Certificate(NamedTuple):
    table: list
    sigma: F
    data_error: F
    extra_squared: F

    def interval(self, x, y):
        """Enclose the exact upper radius by rounding its square root upwards."""
        z = at(self.table, x, y)
        radius = upper_root(self.extra_squared)
        return z-self.data_error, z+self.data_error+radius


def recover(k, data, epsilon, n):
    """Readings need not be convex. The guarantee assumes a compatible true ceiling."""
    positive(n)
    epsilon = rational(epsilon)
    if epsilon < 0:
        raise ValueError("The data allowance must be nonnegative.")
    a = initial(k, data)
    for _ in range(n):
        old = a
        a = transpose(sweep(transpose(sweep(old))))
        if a == old:
            break
    sigma = defect(a)
    return Certificate(a, sigma, epsilon+F(1, 2*k), min(F(9, 16*n), (k*k*sigma/4)**2))


def second_batch(data, epsilon):
    """Plan the interior requests from the first readings alone. See the step Choosing the second batch."""
    k = positive(len(data)-1)
    e = rational(epsilon)
    if not 0 <= e <= F(1, 8):
        raise ValueError("Use 0 ≤ epsilon ≤ 1/8 for the two-batch theorem.")
    a = [rational(x) for x in data]
    slopes = [F(0)] + [k*(y-x) for x, y in zip(a, a[1:])] + [F(2)]
    residual = [max(F(0), y-x-4*k*e) for x, y in zip(slopes, slopes[2:])]
    parts = [1+int(k*r) for r in residual]
    if sum(parts) > 5*k:
        raise ValueError("No ceiling under the stated promise can give this request count.")
    sites = [F(i*n+j, k*n) for i, n in enumerate(parts) for j in range(1, n)]
    return slopes, residual, parts, sites


def two_batch(data, epsilon, replies):
    """Use second readings in increasing order. Interpolation requests no more data."""
    k = positive(len(data)-1)
    _, _, _, sites = second_batch(data, epsilon)
    if len(replies) != len(sites):
        raise ValueError("Give one answer per new site.")
    points = [(F(i, k), rational(d)) for i, d in enumerate(data)]
    points.extend((x, rational(d)) for x, d in zip(sites, replies))
    points.sort()
    values = []
    j = 0
    for i in range(k*k+1):
        t = F(i, k*k)
        while points[j+1][0] < t:
            j += 1
        a, u = points[j]
        b, v = points[j+1]
        values.append(u+(v-u)*(t-a)/(b-a))
    return values, recover(k*k, values, 3*rational(epsilon)+F(1, 4*k*k), k**4)


def regime(x, y):
    """Read the stability exponent with exact comparisons at the two exceptional cuts."""
    v, u = sorted((rational(x), rational(y)))
    if not 0 <= v <= u <= 1:
        raise ValueError("Both ranks must be in [0,1].")
    a, b = F(3, 8), F(5, 8)
    if v < a or u > b:
        return "outside", F(0)
    if v == a and u == b:
        return "cross corner", F(0)
    if v == u and v in (a, b):
        return "diagonal corner", F(2, 9)
    if v == a or u == b:
        return "edge", F(1, 3)
    return "interior", F(2, 3)


class End(NamedTuple):
    """Coefficients of the added polynomial divided by m = 2/(3e)."""
    h: F
    a: F
    b: F
    c: F

    def data(self):
        h, a, b, c = self
        return h**3*a, h*h*(3*a-b)/2, h*(3*a-3*b+c)

    def witness(self):
        """Exact excess at the midpoint and a second cut 1/8 later, in units of m."""
        h, a, b, c = self
        value = (a+b/2+c/4)/8
        derivative = (3*a+b+c/4)/4
        gap = h**3*value+h*h*derivative/16
        # The previous slack is at least 5/96 and m is smaller than one.
        if not 0 < gap < F(5, 96):
            raise ValueError("The slack check does not justify this witness.")
        return gap


def changes(h, asymmetric):
    """Produce the two changes of section 13. All quantities here are rational."""
    h = rational(h)
    if not 0 < h <= F(1, 8) or type(asymmetric) is not bool:
        raise ValueError("Use 0 < h ≤ 1/8 and a Boolean choice of construction.")
    r = F(1, 256)
    if not asymmetric:
        p = End(h, r, 3*r, 6*r)
        return p, p
    t = h**3/256
    a = r*(F(1, 8)+t/2+2*t*t/3)
    d, f = r*h*(1+2*t), 2*r*h*h
    return End(t, F(2, 3), F(0), F(0)), End(h, a, 3*a+d, 6*a+3*d+f)


def quadratic(x, y):
    """Supplementary floating evaluation, never used as an exact certificate."""
    regime(x, y)
    v, u = sorted((float(x), float(y)))
    a, b = 3/8, 5/8
    def lower(z, w):
        if z <= .25:
            edge, slope = sqrt(z), sqrt(z)-z/3
        else:
            edge, slope = z+.25, .5-exp(-8*(z-.25))/12
        return z-max(0, edge-w)*slope
    if v <= a:
        return lower(v, u)
    if u >= b:
        return v+u-1+lower(1-u, 1-v)
    slope = .5-exp(-1)/12
    return a-slope/4+slope*(v+u-2*a)+4*(1-2*slope)*(v-a)*(u-a)


def decode(z, epsilon, n, read):
    """Return an enclosing ceiling interval and the full transcript of the two tests.

    read(x, y) supplies a rational observation. Closeness to the true cover is a promise.
    """
    z, epsilon = rational(z), rational(epsilon)
    if not 0 <= z <= 1 or epsilon < 0 or type(n) is not int or n < 0 or not callable(read):
        raise ValueError("Use a cut in [0,1], nonnegative allowance and step count, and an oracle.")
    a, b, steps = F(0), min(z, 1-z), []
    for _ in range(n):
        t = (a+b)/2
        left, right = rational(read(z-t, z)), rational(read(z, z+t))
        if min(z-t-left, z-right) <= epsilon:
            b = t
        else:
            a = t
        steps.append((t, left, right, a, b))
    padding = 2*epsilon+upper_root(4*epsilon**2+epsilon)
    return (z-b-padding, z-a), steps


def rounded_arm(x, y, den, up):
    """Exact one-sided rounding of the quadratic cover for min(x,y) ≤ 1/4."""
    v, u = sorted((rational(x), rational(y)))
    if not 0 <= v <= F(1,4) or u > 1 or type(up) is not bool:
        raise ValueError("Use cuts in the root branch and a Boolean rounding direction.")
    positive(den)
    if v <= u*u:
        return F(-(-v*den//1) if up else v*den//1, den)
    # den*G = sqrt(A) - B. Clear the denominator of B before taking the integer root.
    offset = den*v*u/3
    square = (den*(v+3*u)*offset.denominator/3)**2*v
    root = isqrt(square.numerator//square.denominator)
    j = (root-offset.numerator)//offset.denominator
    exact = square == (j*offset.denominator+offset.numerator)**2
    return F(j + int(up and not exact), den)


def rectangles():
    """Signed masses. The second uses diagonal upper and off-diagonal lower bounds."""
    a, b = F(1,4), F(5,16)
    def block(l, r, x):
        return l+(x-l)**2/(r-l)
    h = initial(4,[F(i,4)**2 for i in range(5)])
    wrong = h[1][1]+h[2][2]-h[1][2]-h[2][1]
    first = block(F(7,32), F(9,32), a)
    second = block(a, F(5,8), b)
    t = min(a, max(0, b-F(1,16)))
    cross = min(t, a)+max(0, b-t+a-1)
    return wrong, first, second, cross, first+second-2*cross


def tail_grid(n, k, halves):
    """Evaluate the tail extension for Lambda = (halves/2) M and rho(t)=min(1,kt)."""
    nodes = [F(i,n) for i in range(n+1)]
    def entry(x, y):
        return min(x, y, F(halves,2)*min(x,y)+x*min(1,k*y)+y*min(1,k*x))
    a = [[entry(x,y) for x in nodes] for y in nodes]
    assert a[0] == [0]*(n+1) and a[n] == nodes and a == transpose(a)
    assert all(a[j][i]+a[j+1][i+1] >= a[j+1][i]+a[j][i+1]
               for i,j in product(range(n), repeat=2))
    assert all(2*r[i] >= r[i-1]+r[i+1] for r in a for i in range(1,n))
    return a


def fixture(k, mode):
    # 0 = exact, 1 or -1 = change first interior cut, 2 = alternating errors.
    def sign(i):
        if mode == 2:
            return (-1)**i
        return mode if i == 1 and k > 1 else 0
    return [F(i,k)**2 + F(sign(i),64) for i in range(k+1)]


def flatten(a):
    return (x for r in a for x in r)


def records():
    """Portable comparison stream. Fractions are reduced and denominators are positive."""
    def line(key, data):
        return key+' '+' '.join(f'{x.numerator}/{x.denominator}' for x in data)
    for k,mode in product(range(1,11),(0,1,-1,2)):
        a = initial(k,fixture(k,mode))
        yield line(f'grid {k} {mode} 0',flatten(a))
        for step in range(1,7):
            a = sweep(a) if step%2 else transpose(sweep(transpose(a)))
            yield line(f'grid {k} {mode} {step}',flatten(a))
            if step%2 == 0:
                yield line(f'defect {k} {mode} {step//2}',[defect(a)])
    for s,n in product(range(2,9),range(1,11)):
        rows = contacts(F(1,s), n)
        for i,(_,_,d) in enumerate(rows,1):
            q = F(i,s*n)
            assert 0 <= (4*q**3-q**4)/3-d <= (q-q*q)/(3*(s*n)**2)
        yield line(f'contact {s} {n}',flatten(rows))
    yield line('signed',rectangles())
    for n,k,h in product((4,8,16),(1,2,4),(0,1,2)):
        yield line(f'tail {n} {k} {h}',flatten(tail_grid(n,k,h)))
    for j,den,up in product(range(1,5),(252,4092,65532),(False, True)):
        z = F(j,16)
        (lo,hi), trace = decode(z, F(1,den), 10, lambda x,y: rounded_arm(x,y,den,up))
        assert lo <= z*z <= hi
        yield line(f'inverse {j} {den} {int(up)}',flatten(trace))


def check_values():
    assert rectangles() == (F(-3,16),F(15,64),F(25,96),F(1,4),F(-1,192))
    assert contacts(F(1,4),1)[-1][2] == F(4,256)
    assert contacts(F(1,4),2)[-1][2] == F(24,5*256)
    assert contacts(F(1,2),2)[-1][2] == F(1,7)
    result = recover(4,fixture(4,0),0,1)
    assert [r[1:4] for r in [[16*x for x in row] for row in result.table[1:4]]] == [
        [2,4,4],[4,6,8],[4,8,10]]
    assert result.sigma == 0 and result.interval(F(1,2),F(1,2)) == (F(1,4),F(1,2))
    assert abs(quadratic(.5,.5) - (3/8+exp(-1)/96)) < 1e-14
    assert quadratic(1/16,1/16) == 5/256
    assert regime(.5, .5)[1] == F(2,3) and regime(1/16, 1/16)[1] == 0
    assert second_batch(fixture(3, 0), 0)[2] == [4,5,4]
    p, q = changes(F(1,16), True)
    assert p.data()[0] == F(2, 3*2**60) and q.witness() >= F(1, 256**3)
    assert abs(quadratic(1/4,1/4)-7/48) < 1e-14


def compare(executable, expected):
    actual = subprocess.run([executable], stdout=subprocess.PIPE, check=True).stdout
    if actual != expected:
        a,b = actual.splitlines(),expected.splitlines()
        i = next((j for j,(x,y) in enumerate(zip(a,b)) if x!=y),min(len(a),len(b)))
        raise ValueError(f"Rust mismatch at record {i+1}: {a[i:i+1].__str__()[:110]} vs "
                         f"{b[i:i+1].__str__()[:110]}")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compare',type=Path,metavar='RELEASE_DIR')
    parser.add_argument('--emit',action='store_true',help='print exact records only')
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("This program requires enabled assertions.")
    check_values()
    output = ''.join(r+'\n' for r in records()).encode('ascii')
    if args.compare:
        compare(args.compare/'common-bounds-controls', output)
    if args.emit:
        print(output.decode('ascii'),end='')
    else:
        print('At 1/16 in units of 1/256: input 1, contacts 4 and 24/5, least bound 5.')
        print('Grid 4 center 3/8, defect 0, data allowance 1/8. Signed checks -3/16 and -1/192.')
        print("One reading: 2/3 inside, 1/3 along an open edge, 2/9 at a diagonal corner.")
        print(len(output.splitlines()), 'records, sha256',sha256(output).hexdigest())
        if args.compare:
            print('The Rust and Python byte streams agree.')
