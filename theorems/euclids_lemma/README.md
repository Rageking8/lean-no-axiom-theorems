# Euclid's lemma

[Wikipedia](https://en.wikipedia.org/wiki/Euclid%27s_lemma) | [Mathlib docs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Prime/Defs.html#Nat.Prime.dvd_or_dvd)

## Lean

[Full proof (114 lines)](euclids_lemma.lean)

Adapted from [`leanprover-community/mathlib4/Mathlib/Data/Nat/Prime/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/a86f3034188fae782b43d2296b591edb936dfd4e/Mathlib/Data/Nat/Prime/Defs.lean#L429) keeping only the forward direction, with minor changes for core Lean and some style tweaks.

```lean4
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem euclids_lemma (p m n : Nat) (h : IsPrime p) :
    p ∣ m * n → p ∣ m ∨ p ∣ n := by
  sorry
```
