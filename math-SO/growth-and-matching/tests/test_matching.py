"""Reader exercises, with independent enumeration and explicit negative cases."""
import itertools as it
from math import comb


def survivors(scales, lengths, budgets):
    return {p for p in it.permutations(lengths)
            if sorted(a*b for a, b in zip(scales, p, strict=True)) == sorted(budgets)}


def test_hidden_and_impossible():
    assert survivors([1,2,3], [1,2,3], [2,3,6]) == {(2,3,1),(3,1,2)}
    assert not survivors([1,2,3], [1,2,3], [2,3,7])
    assert survivors([1,2], [1,2], [2,2]) == {(2,1)}
    assert survivors([2,4,6], [1,2,3], [4,6,12]) == {(2,3,1),(3,1,2)}


def test_costs():
    for m in range(10):
        for k in range(1,5):
            assert sum(sum(p)<=m for p in it.product(range(m+1),repeat=k))==comb(m+k,k)


def test_label_reservations():
    for cap in range(1,4):
        n = 2*cap+1
        for tags in it.product(range(cap), repeat=n):
            choices = [i for i in it.combinations(range(n),3) if len({tags[t] for t in i}) == 1]
            a,b,c = (i+1 for i in choices[0])
            assert b in range(2,n)
            assert sorted([a*b,b*c,c*a])==sorted([a*c,b*a,c*b])
        tight = [i//2 for i in range(n-1)]
        assert all(tight.count(t)==2 for t in range(cap))
