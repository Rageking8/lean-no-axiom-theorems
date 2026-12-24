# Fermat's theorem on sums of two squares

[Wikipedia](https://en.wikipedia.org/wiki/Fermat%27s_theorem_on_sums_of_two_squares) | [Mathlib docs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/SumTwoSquares.html#Nat.Prime.sq_add_sq)

An odd prime $p$ can be written as the sum of two integer squares, $p = a^2 + b^2$, if and only if $p$ leaves remainder $1$ when divided by $4$.

## Lean

[Full proof (713 lines)](fermats_theorem_on_sums_of_two_squares.lean)

```lean4
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem fermats_theorem_on_sums_of_two_squares (p : Nat)
    (hp : IsPrime p) (hp2 : p ≠ 2) :
      (∃ a b : Nat, p = a ^ 2 + b ^ 2) ↔ p % 4 = 1 := by
  sorry
```
