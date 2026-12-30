# If $2^p - 1$ is prime, then $p$ is prime

[Wikipedia](https://en.wikipedia.org/wiki/Mersenne_prime#About_Mersenne_primes) | [Mathlib docs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LucasLehmer.html#Nat.Prime.of_mersenne)

A basic lemma about Mersenne primes: for $2^p - 1$ to be prime, it is necessary but not sufficient that $p$ be prime.

## Lean

[Full proof (42 lines)](if_2_pow_p_sub_1_is_prime_then_p_is_prime.lean)

```lean4
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem if_2_pow_p_sub_1_is_prime_then_p_is_prime (p : Nat)
    (h : IsPrime (2 ^ p - 1)) : IsPrime p := by
  sorry
```
