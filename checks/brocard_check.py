"""Self-contained finite part of the Brocard reduction. Python 3.9+.
No primality or quadratic-residue assumption is needed for the scan.
Run python3 brocard_check.py. All calculations are exact.
"""
from fractions import Fraction as Q
from math import factorial, isqrt

LIMIT = 10**6
ROOTS = {4: 5, 5: 11, 7: 71}


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def is_prime(p):
    return p >= 2 and all(p % k for k in range(2, isqrt(p) + 1))


def sieve(nmax, modulus, candidates):
    # Enumerate all square classes. This even works for composite moduli.
    squares = bytearray(modulus)
    for j in range(modulus // 2 + 1):
        squares[(j*j) % modulus] = 1
    keep = []
    f = 1
    for n in range(1, nmax + 1):
        f = (f*n) % modulus
        if candidates[n] and squares[(f+1) % modulus]:
            keep.append(n)
        else:
            candidates[n] = 0
    return keep


def check():
    candidates = bytearray([1]) * (LIMIT + 1)
    p = LIMIT + 1
    survivors = []
    for step in range(1, 65):
        while not is_prime(p):
            p += 2
        survivors = sieve(LIMIT, p, candidates)
        print(f"{step:2d}  modulus {p}  survivors {len(survivors)}", flush=True)
        if survivors == sorted(ROOTS):
            break
        p += 2
    require(survivors == sorted(ROOTS), 'candidate list differs')
    for n,m in ROOTS.items():
        require(factorial(n)+1 == m*m, 'incorrect known root')
    print("Exact solutions through", LIMIT, list(ROOTS.items()))


def log_interval(x, terms=120):
    # For x>1 use 2*atanh((x-1)/(x+1)), bounding the tail geometrically.
    require(x>1,'log domain')
    t=Q(x-1,x+1)
    s=2*sum(t**(2*j+1)/(2*j+1) for j in range(terms))
    return s,s+2*t**(2*terms+1)/((2*terms+1)*(1-t*t))


def arithmetic():
    require(4*Q(167,100)**8<243 and 4*Q(1269,1000)**8<27, 'radicals')
    require((Q(167,100)+Q(1269,1000)-2)/2 > Q(7,15),'slope')
    lo2,hi2=log_interval(2)
    _,hi3=log_interval(3)
    lo10,hi10=log_interval(10)
    require(Q(13,2)*hi3-lo2-Q(483,100)<2 and hi3/2<2,'cyclic overhead')
    require(Q(15,2)*(2+Q(19,10)*hi2+2*(hi2+hi3))<52,'cyclic constant')
    require(Q(15,2)*(hi3/2+Q(19,10)*hi2+2*hi2+3*hi3)<52,'spectral constant')
    require(6*lo10>1+18*hi2,'increasing')
    require(LIMIT*(6*lo10-1-18*hi2)-24*hi10-104-2*hi2>338000,'cutoff')
    print("Rational constant checks passed.")


if __name__ == '__main__':
    arithmetic()
    check()
