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

### Version integer

[Full proof (584 lines)](eulers_four_square_identity_ver_int.lean)

A formalization of the identity over the integers, adapted from [`leanprover/comparator-live/Projects/mathlib-stable/TrustedChallenges/Euler's four-square identity.lean`](https://github.com/leanprover/comparator-live/blob/93e7140a8b34588fd1cfabf285a20520e5236139/Projects/mathlib-stable/TrustedChallenges/Euler's%20four-square%20identity.lean#L2-L6) with minor tweaks on the style.

```lean4
theorem eulers_four_square_identity_ver_int (a b c d p q r s : Int) :
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) =
      (a * p - b * q - c * r - d * s) ^ 2 +
      (a * q + b * p + c * s - d * r) ^ 2 +
      (a * r - b * s + c * p + d * q) ^ 2 +
      (a * s + b * r - c * q + d * p) ^ 2 := by
  sorry
```
