# Bézout's identity

[Wikipedia](https://en.wikipedia.org/wiki/B%C3%A9zout%27s_identity) | [Mathlib docs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Int/GCD.html#Nat.gcd_eq_gcd_ab)

For any integers $a$ and $b$, there exist integers $x$ and $y$ such that $ax + by = gcd(a, b)$.

## Lean

### Version `Int.gcd`

[Full proof (151 lines)](bezouts_identity_ver_int_gcd.lean)

```lean4
theorem bezouts_identity_ver_int_gcd (a b : Int) :
    ∃ x y : Int, a * x + b * y = Int.gcd a b := by
  sorry
```
