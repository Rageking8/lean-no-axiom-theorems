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

### Version custom gcd

[Full proof (132 lines)](bezouts_identity_ver_custom_gcd.lean)

This version uses a custom `IntGcd` instead of core Lean's `Int.gcd`, to reduce the chance that the theorem will depend on an axiom in future versions of Lean. To preserve this benefit, the full proof should not use Lean's `Nat.gcd` or `Int.gcd`, either directly or indirectly.

```lean4
def IntGcd (a b : Int) : Nat :=
  go a.natAbs a.natAbs b.natAbs
where
  go : Nat → Nat → Nat → Nat
    | 0,        _,     b => b
    | _ + 1,    0,     b => b
    | fuel + 1, a + 1, b => go fuel (b % (a + 1)) (a + 1)

theorem bezouts_identity_ver_custom_gcd (a b : Int) :
    ∃ x y : Int, a * x + b * y = IntGcd a b := by
  sorry
```
