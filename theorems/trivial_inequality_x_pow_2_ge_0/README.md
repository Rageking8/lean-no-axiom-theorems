# Trivial inequality: $x^2 \ge 0$

[Mathlib docs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Order/Ring/Unbundled/Basic.html#sq_nonneg)

For all $x$, $x^2 \ge 0$.

## Lean

### Version natural

[Full proof (7 lines)](trivial_inequality_x_pow_2_ge_0_ver_nat.lean)

```lean4
theorem trivial_inequality_x_pow_2_ge_0_ver_nat (x : Nat) :
    x ^ 2 ≥ 0 := by
  sorry
```

### Version integer

[Full proof (9 lines)](trivial_inequality_x_pow_2_ge_0_ver_int.lean)

```lean4
theorem trivial_inequality_x_pow_2_ge_0_ver_int (x : Int) :
    x ^ 2 ≥ 0 := by
  sorry
```

### Version rational

[Full proof (170 lines)](trivial_inequality_x_pow_2_ge_0_ver_rat.lean)

```lean4
def RatPow (q : Rat) (n : Nat) : Rat :=
  if h : _ ∧ _ then ⟨q.num ^ n, q.den ^ n, h.1, h.2⟩ else q

theorem trivial_inequality_x_pow_2_ge_0_ver_rat (x : Rat) :
    RatPow x 2 ≥ { num := 0 } := by
  sorry
```
