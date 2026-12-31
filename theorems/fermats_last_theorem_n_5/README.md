# Fermat's Last Theorem (n = 5)

[Wikipedia](https://en.wikipedia.org/wiki/Proof_of_Fermat%27s_Last_Theorem_for_specific_exponents#n_=_5)

For all positive integers $a$, $b$, $c$, $a^5 + b^5 \ne c^5$.

## Lean

[Full proof (1701 lines)](fermats_last_theorem_n_5.lean)

```lean4
theorem fermats_last_theorem_n_5 (a b c : Nat) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) : a ^ 5 + b ^ 5 ≠ c ^ 5 := by
  sorry
```
