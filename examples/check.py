"""Construct polynomials with prescribed exponent sets and check the examples.

Python 3.10+, no third-party dependencies. Coefficients are in ascending order.
Run without arguments for the test suite, or supply gaps on the command line.
"""
from argparse import ArgumentParser
from math import comb


def check(ok, why):
    if not ok:
        raise ValueError(why)


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def valid(gaps):
    """All failures of additivity would have to sum to one of the given gaps."""
    return (all(isinstance(g, int) and g > 0 for g in gaps) and
            all(i in gaps or g-i in gaps for g in gaps for i in range(1, g)))


def weights(gaps):
    f = max(gaps)
    e = 1 << (20*f)
    w = [1] * (10*f)
    w[1] = 4*e
    for g in range(2, 2*f+2):
        if g not in gaps:
            w[1+g] = 1 << (20*f+4-2*g)
    return w


def polynomial(gaps):
    """Explicit construction in Theorem 1. Returns the coefficient list."""
    gaps = set(gaps)
    check(valid(gaps), "complement must be additive in the positive integers")
    if not gaps:
        return [1, 1]
    f = max(gaps)
    w = weights(gaps)
    d, n = 10*f, 100*f
    out = []
    for k in range(3*n+1):
        c = comb(3*n, k)
        out.extend(c*a for a in w)
    for k in range(n+1):
        out[2+d*(n+k)] += (-1)**k * (comb(n, k) << (20*f+2*n))
    return out


def signed_row(a, b):
    """Coefficients of (1+y)^a (1-y)^b from a first-order differential identity."""
    prev, cur = 0, 1
    yield cur
    for k in range(a+b):
        nxt, rem = divmod((a-b)*cur + (k-1-a-b)*prev, k+1)
        check(not rem, "nonintegral recurrence")
        prev, cur = cur, nxt
        yield cur


def power(gaps, r):
    """Compute B^r by grouping signed copies. No coefficient majorants are used."""
    if not gaps:
        return [comb(r, k) for k in range(r+1)]
    f = max(gaps)
    d, n = 10*f, 100*f
    out = [0] * (1+r*(d*(3*n+1)-1))
    labels = [1]
    w = weights(gaps)
    for j in reversed(range(r+1)):
        factor = comb(r, j)
        shifted = [(i+2*j+d*j*n, v*factor) for i, v in enumerate(labels)]
        for k, c in enumerate(signed_row(3*n*(r-j), n*j)):
            if c:
                h = d*k
                shift = j*(20*f+2*n)
                for i, v in shifted:
                    out[h+i] += (v*c) << shift
        if j:
            labels = mul(labels, w)
    return out


def verify(gaps, verbose=False):
    check(valid(gaps), "invalid gap set")
    f = max(gaps, default=0)
    p = polynomial(gaps)
    degree = len(p)-1
    check(p[0] == p[-1] == 1, "endpoints")
    if f:
        check(degree == 10*f*(300*f+1)-1, "degree")
        check(max(map(abs, p)) <= 5 << (320*f), "height")
    total = 0
    for r in range(1, 2*f+2):
        a = power(gaps, r)
        check(len(a) == r*degree+1 and a[0] == a[-1] == 1, "power endpoints")
        check(sum(a) == sum(p)**r, "evaluation at one")
        if r == 1:
            check(a == p, "expanded first power")
        if r in gaps:
            k = 2*r + 10*f*(150*f*r+1)
            check(0 <= k < len(a) and a[k] < 0, "prescribed negative coefficient")
            result = f"negative at x^{k}"
        else:
            check(min(a) > 0, "expected strict positivity")
            result = "strictly positive through the degree"
        total += len(a)
        if verbose:
            print(f"r={r}  {result}")
    print(f"gaps={sorted(gaps)}  degree={degree}  coefficients checked={total}")


def tests():
    a = [1, 2, -1, 2, 1]
    b = mul(a, a)
    c = mul(b, a)
    fifth = mul(b, c)
    check(a[2] == -1 and b == [1, 4, 2, 0, 11, 0, 2, 4, 1], "quartic square")
    check(c[6] == -7 and min(fifth) == 1 and fifth[10] == 29, "quartic cube/fifth")
    check(not valid({2}) and not valid({1, 4}), "invalid gap examples")
    print("Quartic passes exactly at 2 and all exponents >= 4 by additivity.")
    p = [1, 2, -1, 3, 2, 1]
    square = mul(p, p)
    check(min(square) == min(mul(p, square)) == 1, "quintic square and cube")
    print("Quintic square and cube both have minimum coefficient 1.")
    for a in range(10):
        for b in range(10):
            direct = mul([comb(a, i) for i in range(a+1)],
                         [(-1)**i*comb(b, i) for i in range(b+1)])
            check(direct == list(signed_row(a, b)), "signed row")
    cases = []
    for mask in range(8):
        gaps = {i+1 for i in range(3) if mask & (1 << i)}
        if valid(gaps):
            cases.append(gaps)
            verify(gaps)
    check(cases == [set(), {1}, {1, 2}, {1, 3}, {1, 2, 3}], "enumeration")
    # Entire square by ordinary convolution, independently of signed_row.
    p = polynomial({1})
    check(mul(p, p) == power({1}, 2), "direct convolution")
    # The first possible carry hits the central coefficient of the positive row.
    gaps = set(range(1, 6))
    f = r = 5
    w = weights(gaps)
    d = 10*f
    k = 2*r+d*(150*f*r+1)
    check(12*r == 2*r+d and (k-12*r)//d == 150*f*r and w[12] > 1, "carry")
    check(power(gaps, r)[k] < 0, "carry witness")
    print(f"F=r=5  first carry present  negative at x^{k}")
    print("PASS")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--gaps", nargs="*", type=int, help="small omitted positive integers")
    args = parser.parse_args()
    if args.gaps is None:
        tests()
    else:
        if any(g > 6 for g in args.gaps):
            parser.error("this demonstration limits F to 6 for time and memory")
        verify(set(args.gaps), verbose=True)
