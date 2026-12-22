# $\sqrt{2}$ irrational

$\sqrt{2}$ is irrational.

## Lean

[Full proof (215 lines)](sqrt_two_irrational.lean)

```lean4
theorem sqrt_two_irrational :
    ¬ ∃ p q : Nat, q ≠ 0 ∧ p ^ 2 = 2 * q ^ 2 := by
  sorry
```
