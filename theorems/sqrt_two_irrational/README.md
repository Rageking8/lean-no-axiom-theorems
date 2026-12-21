# $\sqrt{2}$ irrational

$\sqrt{2}$ is irrational.

## Lean

```lean4
theorem sqrt_two_irrational :
    ¬ ∃ p q : Nat, q ≠ 0 ∧ p ^ 2 = 2 * q ^ 2 := by
  sorry
```
