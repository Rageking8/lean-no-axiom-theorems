# Euler's four-square identity

[Wikipedia](https://en.wikipedia.org/wiki/Euler%27s_four-square_identity) | [Mathlib docs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/SumFourSquares.html#Nat.euler_four_squares)

Euler's four-square identity says that the product of two numbers, each a sum of four squares, is itself a sum of four squares.

## Lean

### Version natural

[Full proof (252 lines)](eulers_four_square_identity_ver_nat.lean)

A formalization of the identity over the natural numbers, adapted from [`leanprover-community/mathlib4/Mathlib/NumberTheory/SumFourSquares.lean`](https://github.com/leanprover-community/mathlib4/blob/36878561658c0677ba31eeff99ee19d71aa02b39/Mathlib/NumberTheory/SumFourSquares.lean#L32-L37) with minor changes to work in core Lean.

```lean4
theorem eulers_four_square_identity_ver_nat (a b c d x y z w : Nat) :
    ((a : Int) * x - b * y - c * z - d * w).natAbs ^ 2 +
      ((a : Int) * y + b * x + c * w - d * z).natAbs ^ 2 +
      ((a : Int) * z - b * w + c * x + d * y).natAbs ^ 2 +
      ((a : Int) * w + b * z - c * y + d * x).natAbs ^ 2 =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) *
      (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by
  sorry
```
