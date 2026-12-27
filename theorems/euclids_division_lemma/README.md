# Euclid's division lemma

[Wikipedia](https://en.wikipedia.org/wiki/Euclidean_division#Division_theorem)

Euclid's division lemma (also known as the division theorem or division algorithm) says that dividing an integer $a$ by a non-zero integer $b$ gives exactly one integer quotient $q$ and one integer remainder $r$ such that $a = bq + r$ and $r$ is non-negative and smaller in size than $b$.

## Lean

### Version natural

[Full proof (46 lines)](euclids_division_lemma_ver_nat.lean)

For all $a, b \in ℕ$ with $b \gt 0$, there exist unique $q, r \in ℕ$ such that $a = bq + r$ and $r \lt b$.

```lean4
theorem euclids_division_lemma_ver_nat (a b : Nat) (hb : 0 < b) :
    ∃ q r : Nat, (a = b * q + r ∧ r < b) ∧ ∀ q' r' : Nat,
      (a = b * q' + r' ∧ r' < b) → q' = q ∧ r' = r := by
  sorry
```

### Version integer

[Full proof (144 lines)](euclids_division_lemma_ver_int.lean)

For all $a, b \in ℤ$ with $b \gt 0$, there exist unique $q, r \in ℤ$ such that $a = bq + r$ and $0 \le r \lt b$.

```lean4
theorem euclids_division_lemma_ver_int (a b : Int) (hb : 0 < b) :
    ∃ q r : Int, (a = b * q + r ∧ 0 ≤ r ∧ r < b) ∧ ∀ q' r' : Int,
      (a = b * q' + r' ∧ 0 ≤ r' ∧ r' < b) → q' = q ∧ r' = r := by
  sorry
```

### Version general

[Full proof (224 lines)](euclids_division_lemma_ver_gen.lean)

For all $a, b \in ℤ$ with $b \ne 0$, there exist unique $q, r \in ℤ$ such that $a = bq + r$ and $0 \le r \lt \lvert b \rvert$.

```lean4
theorem euclids_division_lemma_ver_gen (a b : Int) (hb : b ≠ 0) :
    ∃ q r : Int, (a = b * q + r ∧ 0 ≤ r ∧ r < b.natAbs) ∧
      ∀ q' r' : Int, (a = b * q' + r' ∧ 0 ≤ r' ∧ r' < b.natAbs) →
      q' = q ∧ r' = r := by
  sorry
```
