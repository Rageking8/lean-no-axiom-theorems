# Sophie Germain's identity

[Wikipedia](https://en.wikipedia.org/wiki/Sophie_Germain%27s_identity) | [Mathlib docs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Ring/Identities.html#pow_four_add_four_mul_pow_four)

A polynomial identity for $x^4 + 4y^4$.

## Lean

### Version squares

[Full proof (193 lines)](sophie_germains_identity_ver_squares.lean)

$x^4 + 4y^4 = ((x + y)^2 + y^2) \cdot ((x - y)^2 + y^2)$

```lean4
theorem sophie_germains_identity_ver_squares (x y : Int) :
    x ^ 4 + 4 * y ^ 4 = ((x + y) ^ 2 + y ^ 2) *
      ((x - y) ^ 2 + y ^ 2) := by
  sorry
```

### Version expanded

[Full proof (143 lines)](sophie_germains_identity_ver_expanded.lean)

$x^4 + 4y^4 = (x^2 + 2xy + 2y^2) \cdot (x^2 - 2xy + 2y^2)$

```lean4
theorem sophie_germains_identity_ver_expanded (x y : Int) :
    x ^ 4 + 4 * y ^ 4 = (x ^ 2 + 2 * x * y + 2 * y ^ 2) *
      (x ^ 2 - 2 * x * y + 2 * y ^ 2) := by
  sorry
```
