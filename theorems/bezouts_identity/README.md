# Bézout's identity

[Wikipedia](https://en.wikipedia.org/wiki/B%C3%A9zout%27s_identity) | [Mathlib docs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Int/GCD.html#Nat.gcd_eq_gcd_ab)

For any integers $a$ and $b$, there exist integers $x$ and $y$ such that $ax + by = gcd(a, b)$.

## Lean

### Version `Int.gcd`

[Full proof (151 lines)](bezouts_identity_ver_int_gcd.lean)

This version uses core Lean's `Int.gcd`. In current Lean versions, `Int.gcd` does not depend on any axioms, although it previously depended on `propext`. If a future version of `Int.gcd` depends on axioms again, this version will be modified or even removed.

```lean4
theorem bezouts_identity_ver_int_gcd (a b : Int) :
    ∃ x y : Int, a * x + b * y = Int.gcd a b := by
  sorry
```
