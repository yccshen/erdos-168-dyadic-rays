"""Finite exact illustration of the definitions; not a proof."""

from fractions import Fraction


def colour_counts(x):
    counts = [0, 0, 0]
    v = 0
    power3 = 1
    while power3 <= x:
        u = 0
        power2 = 1
        while power2 * power3 <= x:
            counts[(u - v) % 3] += 1
            u += 1
            power2 *= 2
        v += 1
        power3 *= 3
    return tuple(counts)


def unit(colour):
    return tuple(int(r == colour % 3) for r in range(3))


def correction(x):
    power2 = 1
    while 2 * power2 <= x:
        power2 *= 2
    n = power2.bit_length() - 1
    if x < Fraction(3, 2) * power2:
        return unit(n)
    if x < Fraction(27, 16) * power2:
        return unit(n + 1)
    return (0, 0, 0)


def corrected_counts(x):
    return tuple(a - b for a, b in zip(colour_counts(x), correction(x)))


def h(x):
    b = 0
    power3 = 3
    while power3 <= x:
        b += 1
        power3 *= 3
    return (b + 1) % 3


def epsilon(x):
    if x < 2:
        return 0
    old = corrected_counts(x / 2)
    minimum = min(old)
    colours = {(-1 - k) % 3 for k in range(h(x))}
    return int(all(r in colours for r in range(3) if old[r] == minimum))


def deviation(counts):
    return min(counts) - Fraction(sum(counts), 3)


def main():
    for t in (1, 3, 7):
        prefix = "".join(str(epsilon(Fraction(2**j * t))) for j in range(1, 25))
        print(f"t={t} {prefix}")

    assert epsilon(Fraction(2)) == 0
    assert corrected_counts(Fraction(1)) == (0, 0, 0)
    assert epsilon(Fraction(4)) == 1
    assert corrected_counts(Fraction(2)) == (1, 0, 0)
    assert h(Fraction(9)) == 0
    assert epsilon(Fraction(9)) == 0
    print("ties and h=0: OK")

    nearby = Fraction(1, 1_000_000)
    assert correction(Fraction(3, 2) - nearby) == unit(0)
    assert correction(Fraction(3, 2)) == unit(1)
    assert correction(Fraction(27, 16) - nearby) == unit(1)
    assert correction(Fraction(27, 16)) == (0, 0, 0)
    print("correction boundaries: OK")

    checks = 0
    for t in (1, 3, 7):
        for j in range(1, 17):
            x = Fraction(2**j * t)
            change = deviation(corrected_counts(x)) - deviation(corrected_counts(x / 2))
            assert change == epsilon(x) - Fraction(h(x), 3)
            checks += 1
    print(f"{checks} doubling recurrences: OK")
    print("finite illustration, not a proof")


if __name__ == "__main__":
    main()
