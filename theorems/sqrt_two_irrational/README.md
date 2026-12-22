# $\sqrt{2}$ irrational

[Wikipedia](https://en.wikipedia.org/wiki/Square_root_of_2#Proofs_of_irrationality) | [Mathlib docs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Real/Irrational.html#irrational_sqrt_two)

$\sqrt{2}$ is irrational.

## Lean

[Full proof (215 lines)](sqrt_two_irrational.lean)

```lean4
theorem sqrt_two_irrational :
    ¬ ∃ p q : Nat, q ≠ 0 ∧ p ^ 2 = 2 * q ^ 2 := by
  sorry
```
