"""Replay literal 3n+1 arithmetic using only the witnesses supplied by the harness."""


def shortcut(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def check_cycle(world):
    start = x = world["start"]
    for index, expected in enumerate(world["word"], 1):
        if str(x % 2) != expected:
            return True, f"shortcut {index}: x={x}, parity {x % 2} versus {expected}"
        x = shortcut(x)
    return x != start, f"closure endpoint {x} versus entry {start}"


def check_planted5(world):
    return False, "finite word and affine-price identities do not test the terminal label"


def check_escape5n1(world):
    assert len(world["samples"]) == len(world["bit_deltas"])
    mismatches = 0
    for start, expected in zip(world["samples"], world["bit_deltas"]):
        x = start
        for _ in range(world["steps"]):
            x = shortcut(x)
        mismatches += x.bit_length() - start.bit_length() != expected
    return mismatches > 0, f"literal bit-length changes differ on {mismatches}/{len(world['samples'])} samples"
