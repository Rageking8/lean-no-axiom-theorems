# Denumerability of the rationals

[Wikipedia](https://en.wikipedia.org/wiki/Rational_number#Countability) | [Mathlib docs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Rat/Denumerable.html#Rat.instDenumerable)

The rationals are denumerable, meaning there is a bijection between the natural numbers and the rational numbers, so all the rationals can be listed in a sequence in which each appears exactly once.

## Lean

### Version invertible

[Full proof (119 lines)](denumerability_of_the_rationals_ver_invert.lean)

```lean4
theorem denumerability_of_the_rationals_ver_invert : ∃ (f : Nat → Rat)
    (g : Rat → Nat), (∀ n, g (f n) = n) ∧ (∀ q, f (g q) = q) := by
  sorry
```

### Version bijective

[Full proof (274 lines)](denumerability_of_the_rationals_ver_biject.lean)

```lean4
theorem denumerability_of_the_rationals_ver_biject : ∃ f : Nat → Rat,
    (∀ m n, f m = f n → m = n) ∧ (∀ q, ∃ n, f n = q) := by
  sorry
```
