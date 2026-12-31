"""Built-in argument predicates evaluated against Collatz failure-world controls."""

from __future__ import annotations

from typing import Callable

PredicateFn = Callable[[dict[str, object]], bool]


def slope_only_toy(w: dict[str, object]) -> bool:
    """Flawed argument that only checks whether 2^L > 3^O (ignores B ≡ 0 mod D and mult)."""
    return (1 << int(w["L"])) > (3 ** int(w["O"]))


def exact_divisibility_collatz(w: dict[str, object]) -> bool:
    """Exact 3n+1 cycle criterion: requires mult==3, d==1, D!=0, and B ≡ 0 (mod |D|)."""
    return (
        int(w["mult"]) == 3
        and int(w["d"]) == 1
        and int(w["D"]) != 0
        and (int(w["B"]) % abs(int(w["D"])) == 0)
    )


PREDICATES: dict[str, tuple[PredicateFn, str]] = {
    "slope_only_toy": (
        slope_only_toy,
        "Toy check 2^L > 3^O only (expected BLIND on S20, N92, 3n+5, 3n+7, 5n+1).",
    ),
    "exact_divisibility_collatz": (
        exact_divisibility_collatz,
        "Exact 3n+1 divisibility D | B(w) (expected BREAKS on all false/surgery worlds).",
    ),
}


def evaluate_predicate(name: str, witnesses: list[dict[str, object]]) -> list[dict[str, str]]:
    """Return BREAKS/BLIND verdicts for predicate `name` across cycle control witnesses."""
    if name not in PREDICATES:
        raise KeyError(f"Unknown predicate {name!r}; available: {sorted(PREDICATES)}")
    fn, _ = PREDICATES[name]
    out: list[dict[str, str]] = []
    for w in witnesses:
        admitted = fn(w)
        # Every control in CYCLE_CONTROLS is a NON-3n+1 cycle (either another world or a surgery).
        # If the predicate rejects it -> BREAKS (argument has teeth!).
        # If the predicate lets it pass -> BLIND (argument fails to distinguish the false world!).
        verdict = "BLIND" if admitted else "BREAKS"
        out.append(
            {
                "control": str(w["name"]),
                "kind": str(w["kind"]),
                "verdict": verdict,
                "detail": (
                    f"L={w['L']} O={w['O']} mult={w['mult']} d={w['d']} "
                    f"D={w['D']} B%absD={w['B_mod_absD']}"
                ),
            }
        )
    return out
