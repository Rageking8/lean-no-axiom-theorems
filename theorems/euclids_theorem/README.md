# Euclid's theorem

There exists infinitely many prime numbers.

## Lean

[Full proof (135 lines)](euclids_theorem.lean)

```lean4
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem euclids_theorem (n : Nat) :
    ∃ p : Nat, n ≤ p ∧ IsPrime p := by
  sorry
```
