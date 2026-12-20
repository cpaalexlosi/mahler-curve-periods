"""Finite exact checks for the companion paper. Standard library, Python 3.10+.
Run python -B checks.py with assertions enabled. These checks do not verify ST,
transcendence, the ineffective threshold in n, or priority of the results.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from random import Random


def digits_value(s, b):
    value = 0
    for start in range(0, len(s), 500):
        chunk = s[start:start+500]
        value = value * b**len(chunk) + int(chunk, b)
    return Fraction(value, b**len(s))


def short_primitive(s):
    # Canonical representative of a periodic word, up to shift.
    w = s[:(s+s).index(s, 1)]
    return min(w[j:]+w[:j] for j in range(len(w)))


def compress(word, n, base=2):
    N = len(word)
    assert n >= 2 and N >= 2*n and N % n == 0
    P = lambda h: len({word[i:i+h] for i in range(N-h+1)})
    C = (P(n)+n-1)//n
    A = 12*C
    m = (n+1)//2
    while P(m+1)-P(m) > 3*C:
        m += 1
        assert m < n
    assert P(m+1) <= (C+1)*n

    nodes = [word[i:i+m] for i in range(N-m+1)]
    incoming, outgoing = defaultdict(set), defaultdict(set)
    for x, y in zip(nodes, nodes[1:]):
        incoming[y].add(x)
        outgoing[x].add(y)
    marked = {nodes[0], nodes[-1]} | {
        x for x in set(nodes) if len(incoming[x]) != 1 or len(outgoing[x]) != 1}
    assert len(marked) <= A
    stops = [i for i, x in enumerate(nodes) if x in marked]
    paths = list(zip(stops, stops[1:]))
    types = {}
    for s, t in paths:
        # A path type is the edge list from a marked vertex to the next.
        types[word[s:s+m+1]] = word[s:t]
    assert len(types) <= 16*C and sum(map(len, types.values())) <= P(m+1)
    assert sum((len(w)+n-1)//n for w in types.values()) <= 18*C

    # Each signed term is (start position, sign, rational block).
    terms, witnesses, phase = [], {}, {}
    def literal(s, t):
        for i in range(s, t, n):
            terms.append((i, 1, digits_value(word[i:min(i+n, t)], base)))

    def window(start):
        last, options = {}, []
        for i in range(start, start+A+1):
            x = nodes[stops[i]]
            if x in last:
                options.append((i-last[x], last[x], i))
            last[x] = i
        count, a, b = min(options)
        s, t = stops[a], stops[b]
        assert count <= A and 4*A*(t-s) < count*m
        departures = {nodes[stops[i]] for i in range(a, b)}
        assert len(departures) == count
        period = word[s:t]
        cls = short_primitive(period)
        if cls not in witnesses:
            assert all(departures.isdisjoint(v[0]) for v in witnesses.values())
            witnesses[cls] = departures, len(period)
        val = Fraction(int(period, base), base**len(period)-1)
        assert phase.setdefault(nodes[s], val) == val
        return s, val, cls, period

    short = [4*A*(t-s)<m for s,t in paths]
    j = 0
    while j < len(paths):
        if not short[j]:
            literal(*paths[j])
            j += 1
            continue
        start = j
        while j < len(paths) and short[j]:
            j += 1
        if j-start < 2*A:
            for edge in paths[start:j]:
                literal(*edge)
        else:
            u, val, cls, per = window(start)
            v, val2, cls2, _ = window(j-A)
            assert cls == cls2 and v > u
            assert all(word[h] == per[(h-u)%len(per)] for h in range(u, v))
            assert val == digits_value(word[u:v], base) + val2/base**(v-u)
            for s,t in paths[start:j]:
                if t <= u or s >= v:
                    literal(s,t)
            terms.extend([(u,1,val),(v,-1,val2)])
    literal(N-m,N)

    total_periods = sum(k for marks,k in witnesses.values())
    assert 4*total_periods <= m
    B = base**n
    for _, d in witnesses.values():
        B *= base**d-1
    vals = {y for _,_,y in terms}
    assert len(vals) <= 31*C
    assert all(B % v.denominator == 0 for v in vals)
    assert B**4 <= base**(5*n)
    assert sum(sgn*v/base**start for start,sgn,v in terms) == digits_value(word,base)
    return len(witnesses), len(phase)


def test_shifts():
    checked = 0
    # Stress the square submatrix of pivots, including ties and negative exponents.
    rng = Random(219)
    for _ in range(400):
        weights = (rng.randint(-2, 2), rng.randint(-2, 2))
        supp = {a for a in product(range(-2,3), repeat=2) if rng.randrange(3)==1}
        supp.add((0,0))
        key = lambda a: (sum(x*y for x,y in zip(weights,a)), a)
        lead = max(supp, key=key)
        box = sorted(product(range(-3,4), repeat=2), key=key)
        pos = {(x+lead[0],y+lead[1]): i for i,(x,y) in enumerate(box)}
        for i,(x,y) in enumerate(box):
            hits = [pos[(x+j,y+k)] for j,k in supp if (x+j,y+k) in pos]
            assert max(hits) == i and hits.count(i)==1
        checked += 1
    return checked


def test_tau():
    checked = 0
    tm = lambda j: j.bit_count()%2
    for D in (1,2,4,8,16,32,64,128):
        a = sum(Fraction(tm(j), 2**(j+1)) for j in range(D))
        for J in (1,2,3,7,13):
            left = sum(Fraction(tm(j), 2**(j+1)) for j in range(J*D))
            right = sum((tm(h)*(1-Fraction(1,2**D))+(1-2*tm(h))*a)
                        /2**(h*D) for h in range(J))
            assert left == right
            checked += 1
    # 2*(600 C^2 - upper_bound) = 239 C^2 - 93 C - 4 > 0 for C>=1.
    assert 239-93-4 > 0 and 600*9 < 3000*2
    return checked


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be active.')
    shift_count = test_shifts()
    tau_count = test_tau()
    count = 0
    for b,N in ((2,12),(3,8)):
        for w in product('012'[:b], repeat=N):
            for n in range(2,N//2+1):
                if N % n == 0:
                    compress(''.join(w),n,b)
                    count += 1
    print('Finite words and block lengths checked:', count)
    for base,per in [(2,'0'),(2,'01'),(2,'001'),(3,'102')]:
        n = 480
        word = (per*((n*12+len(per)-1)//len(per)))[:n*12]
        # A single pure cycle is cut at start/end marks.
        w,p = compress(word,n,base)
        assert w >= 1
        print('Long short-path run:',base,per,'classes',w,'phases',p)
    s = list("01"*6000)
    for j in (3600, 7501):
        s[j] = str(1-int(s[j]))
    cl, ph = compress("".join(s), 1200)
    assert cl == 1 and ph == 2
    print("Shared denominator case: classes", cl, "phases", ph)
    print(f'{shift_count} translations, {tau_count} Thue-Morse truncations and all word tests passed.')
