# Fermat's Last Theorem (n = 4)

[Wikipedia](https://en.wikipedia.org/wiki/Proof_of_Fermat's_Last_Theorem_for_specific_exponents#n_=_4) | [Mathlib docs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/FLT/Four.html#fermatLastTheoremFour)

For all positive integers $a$, $b$, $c$, $a^4 + b^4 \ne c^4$.

## Lean

[Full proof (459 lines)](fermats_last_theorem_n_4.lean)

```lean4
theorem fermats_last_theorem_n_4 (a b c : Nat) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) : a ^ 4 + b ^ 4 ≠ c ^ 4 := by
  sorry
```
