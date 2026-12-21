# Euclid's theorem

There exists infinitely many prime numbers.

## Lean

```lean4
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem exists_infinite_primes (n : Nat) :
    ∃ p : Nat, n ≤ p ∧ IsPrime p := by
  sorry
```
