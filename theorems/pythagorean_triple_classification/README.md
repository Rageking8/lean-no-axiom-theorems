# Pythagorean triple classification

[Wikipedia](https://en.wikipedia.org/wiki/Pythagorean_triple#Generating_a_triple) | [Mathlib docs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/PythagoreanTriples.html#PythagoreanTriple.classification)

Integers $x$, $y$, $z$ satisfy $x^2 + y^2 = z^2$ exactly when, for some integers $k$, $m$, $n$, the numbers $x$ and $y$ are $k(m^2 - n^2)$ and $2kmn$ in either order and $z = \pm k(m^2 + n^2)$.

## Lean

[Full proof (703 lines)](pythagorean_triple_classification.lean)

Adapted from [`leanprover-community/mathlib4/Mathlib/NumberTheory/PythagoreanTriples.lean`](https://github.com/leanprover-community/mathlib4/blob/b9095a9f31018f31a400966fcb15703a24e3623b/Mathlib/NumberTheory/PythagoreanTriples.lean#L606-L611) with minor tweaks on the style.

```lean4
def PythagoreanTriple (x y z : Int) : Prop :=
  x * x + y * y = z * z

theorem pythagorean_triple_classification (x y z : Int) :
    PythagoreanTriple x y z ↔ ∃ k m n : Int,
      (x = k * (m ^ 2 - n ^ 2) ∧ y = k * (2 * m * n) ∨
      x = k * (2 * m * n) ∧ y = k * (m ^ 2 - n ^ 2)) ∧
      (z = k * (m ^ 2 + n ^ 2) ∨ z = -k * (m ^ 2 + n ^ 2)) := by
  sorry
```
