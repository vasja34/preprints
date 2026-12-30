"""Finite controls using coordinates and complete truth tables, without a word reducer."""
from functools import cache
from itertools import combinations, compress, permutations, product


def display(value):
    return "A"*value if value > 0 else "B"*(-value) if value < 0 else "C"


def ends(d, u, v, w):
    return u+d, u-d, v+2*d, v-2*d, w+d, w-d


def disagreement(pairs, lit):
    return "".join(str(int((a in lit) != (b in lit))) for a, b in pairs)


@cache
def law(pattern):
    pairs = tuple(zip(pattern[::2], pattern[1::2]))
    names = sorted(set(pattern))
    return all(disagreement(pairs, set(compress(names, bits))).count("1") % 2 == 0
               for bits in product((0, 1), repeat=len(names)))


def instance(d, u, v, w):
    if not d or len({u, v, w}) != 3:
        raise ValueError("a nonneutral coefficient and three distinct settings are required")
    slots = ends(d, u, v, w)
    # Rename equal classes consistently. This leaves every total binary record intact.
    pattern = tuple(slots.index(i) for i in slots)
    pairs = tuple(zip(slots[::2], slots[1::2]))
    return tuple(disagreement(pairs, {i}) for i in slots), int(law(pattern))


@cache
def devices():
    names = [0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5]
    return tuple(((d, *settings), *instance(d, *settings))
                 for d in names[1:5] for settings in permutations(names, 3))


def probe():
    yield "trial,d,u,v,w,l_plus,l_minus,m_plus,m_minus,r_plus,r_minus,accept"
    for i, (setup, replies, yes) in enumerate(devices(), start=1):
        yield i, *map(display, setup), *replies, yes


def menus():
    yield "selection,questions,transcripts,ambiguous,yes_id,no_id"
    for mask in product((0, 1), repeat=6):
        projected = [{}, {}]
        for i, (_, replies, label) in enumerate(devices(), start=1):
            projected[label].setdefault(tuple(compress(replies, mask)), i)
        no, yes = projected
        both = no.keys() & yes.keys()
        first = min(both) if both else None
        yield ("".join(map(str, mask)), sum(mask), len(no.keys() | yes.keys()),
               len(both), yes.get(first, 0), no.get(first, 0))


def turns():
    yield "display,required,first,second,first_word,second_word,hit"
    for word in ("00012021", "00100212", "00001001111011", "00100001101111"):
        requested = ({'0', '1'}, {'1', '2'}) if len(word) == 8 else ({'0', '1'},)*3
        offsets = (1, 2, 4)[:len(requested)]
        ring = word+word
        rows = {a: "".join(ring[a+j] for j in offsets)
                for a, value in enumerate(word) if value == "0"}
        for m in range(1, 1 << len(offsets)):
            keep = [i for i in range(len(offsets)) if (m >> i) & 1]
            cols = "+".join(str(offsets[i]) for i in keep)
            for a, b in combinations(rows, 2):
                hit = all({rows[a][i], rows[b][i]} == requested[i] for i in keep)
                yield word, cols, a, b, rows[a], rows[b], int(hit)


def ground():
    yield "a,b,c,bb,premise,ac_bc,ab_bb,ab_ne_c"
    for bits in product((0, 1), repeat=4):
        q = dict(zip((1, -1, 0, -2), bits))
        def same(x, y):
            return int(q[x] == q[y])
        yield (*bits, same(1, -1), same(1+0, -1+0), same(1-1, -1-1), 1-same(1-1, 0))


def status(i, x):
    excess = x.count("A")-x.count("B")
    return (excess, excess % 2, 0)[i-1]


def bags():
    yield "menu,markers,first,second,return_word,same,home_first,home_second,translated_first,translated_second"
    words = ["A"*(n-b)+"B"*b for n in range(4) for b in range(n+1)]
    for menu, c, x, y in product((1, 2, 3), (2, 4), words, words):
        u, v = status(menu, x), status(menu, y)
        w = x.translate(str.maketrans("AB", "BA"))
        yield (menu, c, x, y, w, int(u == v), int(c == 2 and u == 0),
               int(c == 2 and v == 0), int(c == 2), int(c == 2 and u == v))
