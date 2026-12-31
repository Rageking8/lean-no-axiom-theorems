# Fermat's Last Theorem (n = 3)

[Wikipedia](https://en.wikipedia.org/wiki/Proof_of_Fermat%27s_Last_Theorem_for_specific_exponents#n_=_3) | [Mathlib docs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/FLT/Three.html#fermatLastTheoremThree)

For all positive integers $a$, $b$, $c$, $a^3 + b^3 \ne c^3$.

## Lean

[Full proof (1104 lines)](fermats_last_theorem_n_3.lean)

```lean4
theorem fermats_last_theorem_n_3 (a b c : Nat) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) : a ^ 3 + b ^ 3 ≠ c ^ 3 := by
  sorry
```
