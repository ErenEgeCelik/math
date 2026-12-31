"""Literal 3n+1 controls evaluated against observed arithmetic witnesses."""


def shortcut(x):
    assert x > 0
    return (3 * x + 1) // 2 if x % 2 else x // 2


def check_cycle(world):
    start = x = world["start"]
    for index, expected in enumerate(world["word"], 1):
        observed = str(x % 2)
        if observed != expected:
            return True, f"shortcut {index}: x={x}, parity {observed} vs {expected}"
        x = shortcut(x)
    return x != start, f"closure {x} vs {start}"


def check_planted5(world):
    count = 0
    for x in range(1, world["limit"] + 1):
        for _ in range(8):
            x = shortcut(x)
            count += 1
        assert x > 0
    return False, f"{count} literal shortcut probes; terminal labels are unobserved"


def check_escape5n1(world):
    mismatches = 0
    assert len(world["samples"]) == len(world["bit_deltas"])
    for start, expected in zip(world["samples"], world["bit_deltas"]):
        x = start
        for _ in range(world["steps"]):
            x = shortcut(x)
        mismatches += x.bit_length() - start.bit_length() != expected
    return mismatches > 0, f"bit-length changes differ on {mismatches}/{len(world['samples'])} samples"
