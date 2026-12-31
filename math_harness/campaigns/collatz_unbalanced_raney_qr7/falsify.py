"""Exact Raney certificates and parity-word closure controls."""


def exponents(bits: str) -> tuple[int, ...]:
    first = bits.index("1")
    offsets = [i for i, bit in enumerate(bits[first:] + bits[:first]) if bit == "1"]
    return tuple(b - a for a, b in zip(offsets, offsets[1:] + [len(bits)]))


def affine(word: tuple[int, ...]) -> tuple[int, int, int]:
    """Return length in binary steps, odd-step multiplier, and affine numerator."""
    clock, multiplier, numerator = 0, 1, 0
    for exponent in word:
        numerator = 3 * numerator + (1 << clock)
        multiplier *= 3
        clock += exponent
    return clock, multiplier, numerator


def valuation(n: int) -> int:
    assert n > 0 and n % 2 == 0
    return (n & -n).bit_length() - 1


def close_word(word: tuple[int, ...], sign: int) -> tuple[int, ...]:
    """Recover and test the unique positive integer candidate of a signed word."""
    clock, multiplier, numerator = affine(word)
    gap = (1 << clock) - multiplier
    if sign * gap <= 0 or numerator % gap:
        return ()
    start = sign * numerator // gap
    if start % 2 != 1:
        return ()
    # The prefix equation modulo 2^(L+1) forces an odd endpoint.
    modulus = 1 << (clock + 1)
    residue = (((1 << clock) - sign * numerator) * pow(multiplier, -1, modulus)) % modulus
    assert start % modulus == residue
    values = []
    x = start
    for exponent in word:
        values.append(x)
        n = 3 * x + sign
        if valuation(n) != exponent:
            return ()
        x = n >> exponent
    return tuple(values) if x == start else ()


def check_cycle(world: dict) -> tuple[bool, str]:
    word = exponents(world["word"])
    clock, multiplier, numerator = affine(word)
    gap = (1 << clock) - multiplier
    plus = close_word(word, 1)
    minus = close_word(word, -1)
    if plus or minus:
        values = plus or minus
        j = values.index(max(values))
        rotated = word[j:] + word[:j]
        prefix_clock = 0
        failures = []
        for r, exponent in enumerate(rotated, 1):
            prefix_clock += exponent
            if 3 ** r >= 1 << prefix_clock:
                failures.append(r)
        origin = f"x_max={values[j]}, +1 Raney failures={failures}"
    else:
        origin = "no signed integer walk"
    remainder = numerator % abs(gap)
    return not plus, (
        f"O={len(word)}, D={gap}, B mod |D|={remainder}, "
        f"+1 closure={bool(plus)}, -1 closure={bool(minus)}, {origin}"
    )


BASE = 54911453939138
SLOPE = 582
CONSTANT = 16
BOX_GROWTH = BASE << SLOPE


def toll(q: int) -> int:
    return 12 * (122 * q + 1)


def capacity(q: int) -> int:
    return BASE ** q // toll(q)


def scale(q: int) -> int:
    return 1 << (SLOPE * q + CONSTANT)


def complexity(word: tuple[int, ...], k: int) -> int:
    return len({tuple(word[(j + h) % len(word)] for h in range(k)) for j in range(len(word))})


def entropy_certificate() -> None:
    q, k, jump = 59, 23375, 396
    factor = lambda k: 36 * 1081 ** k
    unit = lambda k: 1000 ** k
    assert (4 << CONSTANT) * BOX_GROWTH ** q <= 3 ** (k + 1)
    assert (4 << CONSTANT) * BOX_GROWTH ** (q + 1) <= 3 ** (k + jump + 1)
    assert BOX_GROWTH <= 3 ** jump
    assert toll(q + 1) * 1081 ** jump <= toll(q) * BASE * 1000 ** jump
    assert (factor(k + jump) + unit(k + jump)) * toll(q) <= BASE ** q * unit(k + jump)
    cap = factor(k) // unit(k)
    assert k <= cap and cap.bit_length() == 2632
    print(f"Entropy: q={q}, k={k}, jump={jump}, integer cutoff has {cap.bit_length()} bits")


def linear_certificates() -> None:
    # For q >= 1 the affine toll grows by less than a factor of two.
    # This comparison and floor monotonicity give U(q+1) >= 2 U(q).
    assert 2 * toll(1) >= toll(2) and BASE >= 4
    u1 = capacity(1)
    assert 1 << 27095 > 3 ** 17095 and 1 << 27096 < 3 ** 17096
    for num, den, constant, cutoff, k_first, k2 in (
        (1, 1, 1, 609, 633, 1259),
        (1, 1, 10, 623, 638, 1265),
        (2, 1, 1, 2936, 1524, 3033),
        (5, 2, 1, 12454, 5157, 10269),
    ):
        def m(k: int) -> int:
            return num * k // den + constant + 1

        def gain(k: int) -> tuple[int, int]:
            return (1 << (m(k) - 1)) * 3 ** (k + 1), 3 ** (m(k) - 1)

        def excludes(k: int, period: int, q: int) -> bool:
            a, b = gain(k)
            return a >= b * (period * scale(q) + 3)

        # At a fixed residue of k modulo den, gain grows by this exact ratio.
        step_num, step_den = 3 ** den * (1 << num), 3 ** num
        assert step_num > step_den
        k0 = (den * (cutoff - constant) - 1) // num
        assert m(k0) == cutoff
        # First box: cover consecutively in blocks [m(k), m(k+den)-1].
        endpoint = m(k0 + den) - 1
        assert excludes(k0, endpoint, 1)
        assert step_num * endpoint >= step_den * (endpoint + num)
        # At cutoff-1 it suffices to try the largest k in each residue class.
        last = (den * (cutoff - 1 - constant) - 1) // num
        assert all(not excludes(k, cutoff - 1, 1) for k in range(last - den + 1, last + 1))
        assert excludes(k_first, u1, 1)
        assert all(not excludes(k, u1, 1) for k in range(k_first - den, k_first))

        # For q >= 2, fit against the unfloored capacity, whose scaled
        # right-hand side grows by at most BOX_GROWTH at each increment of q.
        a2, b2 = gain(k2)
        assert a2 * toll(2) >= b2 * (BASE ** 2 * scale(2) + 3 * toll(2))
        assert all(not excludes(k, capacity(2), 2) for k in range(k2 - den, k2))
        assert m(k2) <= u1
        jump_blocks, gnum, gden = 0, 1, 1
        while gnum < BOX_GROWTH * gden:
            jump_blocks += 1
            gnum *= step_num
            gden *= step_den
        assert num * jump_blocks <= u1
        print(f"Linear {num}:{den} k + {constant}: O < {cutoff}, "
              f"first-box k={k_first}, q=2 k={k2}, box increment={den * jump_blocks}")


def signed_bounds(word: tuple[int, ...], sign: int) -> None:
    values = close_word(word, sign)
    assert values and len(set(values)) == len(word)
    count = len(word)
    clock, multiplier, _ = affine(word)
    power = 1 << clock
    smallest = min(values)
    assert 3 * abs(power - multiplier) * smallest <= count * max(power, multiplier)
    if sign == 1:
        assert 3 * (power - multiplier) * smallest < count * power
    else:
        j = values.index(max(values))
        assert multiplier > power and 3 ** count > 1 << sum(word[j:] + word[:j])
    for j, x in enumerate(values):
        rotated = word[j:] + word[:j]
        for r in range(count + 1):
            y = values[(j + r) % count]
            lhs = (3 ** (count - r) << sum(rotated[:r])) * y
            if sign == 1:
                assert lhs < power * x if r < count else lhs == power * x
            else:
                assert lhs < multiplier * x if r else lhs == multiplier * x
        for k in range(1, count + 1):
            assert sum(x <= 3 ** k for x in values) <= complexity(word, k)
    for k in range(1, count):
        for m in range(complexity(word, k) + 1, count + 1):
            delta = abs(power - multiplier)
            assert (3 ** (k + 1) << (m - 1)) * delta < (
                3 ** (m - 1) * (count * max(power, multiplier) + 3 * delta)
            )
    # Negation transfers the full prefix residue between the two signs.
    modulus = 1 << (clock + 1)
    _, _, numerator = affine(word)
    residues = [(power - d * numerator) * pow(multiplier, -1, modulus) % modulus for d in (1, -1)]
    assert sum(residues) % modulus == 0


def signed_control_examples() -> None:
    assert close_word((2,), 1) == (1,)
    assert close_word((1, 2), -1) == (5, 7)
    assert close_word((1, 1, 1, 2, 1, 1, 4), -1) == (17, 25, 37, 55, 41, 61, 91)
    for word, sign in (((2,), 1), ((1, 2), -1), ((1, 1, 1, 2, 1, 1, 4), -1)):
        signed_bounds(word, sign)
    word = (2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1)
    count, clock = len(word), sum(word)
    for r in range(count + 1):
        assert 3 ** r <= 1 << sum(word[:r]) <= 2 * 3 ** r
    for j in range(count):
        rotated = word[j:] + word[:j]
        for r in range(count + 1):
            assert 3 ** (count - r) << sum(rotated[:r]) <= 2 << clock
    print("Raney: 306 zero-loss word checks and three signed cycle witnesses")


def minimum_cap(period: int, sign: int) -> int:
    multiplier = 3 ** period
    near_power = 1 << (multiplier.bit_length() - (sign < 0))
    ceiling = period * max(near_power, multiplier) - (sign > 0)
    return ceiling // (3 * abs(near_power - multiplier))


def search_minima(limit: int, sign: int) -> list[tuple[int, int, tuple[int, ...]]]:
    """Enumerate every possible minimum under the signed ceiling for O < limit."""
    caps = [0] + [minimum_cap(o, sign) for o in range(1, limit)]
    largest = max(caps)
    start_class = 3 if sign == 1 else 1
    cycles = [(1, 1, (2,))] if sign == 1 else [(1, 1, (1,))]
    tested, steps = 0, 0
    for start in range(start_class, largest + 1, 4):
        if start == 1 or start % 3 == 0:
            continue
        tested += 1
        x = start
        for period in range(1, limit):
            n = 3 * x + sign
            x = n >> ((n & -n).bit_length() - 1)
            if x <= start:
                steps += period
                if x == start:
                    assert start <= caps[period]
                    word = []
                    y = start
                    for _ in range(period):
                        n = 3 * y + sign
                        e = valuation(n)
                        word.append(e)
                        y = n >> e
                    claimed = tuple(word)
                    assert close_word(claimed, sign)[0] == start
                    cycles.append((start, period, claimed))
                break
        else:
            steps += limit - 1
    print(f"Signed closure 3n{sign:+d}, O<{limit}: max minimum={largest}, "
          f"{tested} starts tested, {steps} steps, cycles={[(x, o) for x, o, _ in cycles]}")
    return cycles


def closure_certificate() -> None:
    for limit in (609, 2936):
        for sign in (1, -1):
            cycles = search_minima(limit, sign)
            minima = [(x, o) for x, o, _ in cycles]
            assert minima == ([(1, 1)] if sign == 1 else [(1, 1), (5, 2), (17, 7)])
            for _, o, w in cycles:
                assert all(complexity(w, k) <= 2 * k + 1 for k in range(1, o))
                if o == 7:
                    assert [complexity(w, k) for k in range(1, o)] == [3, 5, 7, 7, 7, 7]
                    assert complexity(w, 2) > 2 + 2


def cycle_controls() -> None:
    # Canonical parity words from the harness cycle and surgery controls.
    words = (
        ("3n-1_5", "110"),
        ("3n-1_17", "11110111000"),
        ("3n+5_19", "11100"),
        ("3n+5_23", "11010"),
        ("3n+7_5", "1100"),
        ("5n+1_13", "1110000"),
        ("5n+1_17", "1100100"),
        ("S20", "01011101"),
        ("N92", "011110101101110111101001110110111111001111000101010001"),
    )
    for name, word in words:
        breaks, detail = check_cycle({"word": word})
        assert breaks, (name, detail)
        print(f"[BREAKS] {name}: {detail}")

    # The predicate must accept the true cycle at either binary origin.
    for word in ("10", "01"):
        assert not check_cycle({"word": word})[0]

    print("[SKIP] planted-5: the cycle predicate does not test target labels")
    print("[SKIP] 5n+1-escape: the cycle predicate does not test divergent walks")
    print(f"Cycle and surgery controls: {len(words)} of {len(words)} BREAKS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    signed_control_examples()
    entropy_certificate()
    linear_certificates()
    closure_certificate()
    cycle_controls()
    print("All exact checks OK")
