/-
Checked using live.lean-lang.org
Nightly Testing (2026-12-23 without mathlib)

Lean version: 4.39.0-nightly-2026-12-23
Lean git hash: eaca62a86528b9a605694d55f5df39cf05b75bd0
-/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Core's `Nat.mul_assoc` and `Nat.pow_add` use `propext`, so we reprove them. -/
theorem mul_assoc_aux (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, mul_assoc_aux a b c]

theorem two_pow_add_aux (a : Nat) : ∀ b : Nat, 2 ^ (a + b) = 2 ^ a * 2 ^ b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    rw [← Nat.add_assoc, Nat.pow_succ, Nat.pow_succ, two_pow_add_aux a b,
      mul_assoc_aux]

/-- `2 ^ (d * k) = (2 ^ d) ^ k` -/
theorem two_pow_mul_aux (d : Nat) : ∀ k : Nat, 2 ^ (d * k) = (2 ^ d) ^ k
  | 0 => rfl
  | k + 1 => by
    rw [Nat.mul_succ, two_pow_add_aux, Nat.pow_succ, two_pow_mul_aux d k]

/-- `m` divides `(m + 1) ^ k - 1`, stated without subtraction. -/
theorem geom_aux (m : Nat) : ∀ k : Nat, ∃ c, (m + 1) ^ k = m * c + 1
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    cases geom_aux m k with
    | intro c hc =>
      refine ⟨m * c + 1 + c, ?_⟩
      rw [Nat.pow_succ, hc, Nat.mul_succ, Nat.mul_comm (m * c + 1) m,
        Nat.mul_add m (m * c + 1) c, Nat.add_assoc]

/-- `2 ^ n` is a successor. -/
theorem two_pow_succ_aux : ∀ n : Nat, ∃ m, 2 ^ n = m + 1
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    cases two_pow_succ_aux n with
    | intro m hm => exact ⟨m * 2 + 1, by rw [Nat.pow_succ, hm, Nat.succ_mul]⟩

theorem one_ne_two_pow_succ_aux (n : Nat) (h : 1 = 2 ^ (n + 1)) : False := by
  cases two_pow_succ_aux n with
  | intro m hm =>
    rw [Nat.pow_succ, hm, Nat.succ_mul] at h
    exact Nat.noConfusion (Nat.succ.inj h)

/-- `n ↦ 2 ^ n` is injective. -/
theorem two_pow_inj_aux : ∀ a b : Nat, 2 ^ a = 2 ^ b → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => (one_ne_two_pow_succ_aux b h).elim
  | a + 1, 0, h => (one_ne_two_pow_succ_aux a h.symm).elim
  | a + 1, b + 1, h => by
    rw [Nat.pow_succ, Nat.pow_succ] at h
    exact congrArg Nat.succ
      (two_pow_inj_aux a b (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos 1) h))

theorem if_2_p_1_is_prime_then_p_is_prime (p : Nat)
    (h : IsPrime (2 ^ p - 1)) : IsPrime p := by
  cases h with
  | intro h2 hd =>
    constructor
    · match p, h2 with
      | 0, h2 => exact absurd h2 (by decide)
      | 1, h2 => exact absurd h2 (by decide)
      | n + 2, _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))
    · intro d hdp
      cases hdp with
      | intro k hk =>
        cases two_pow_succ_aux d with
        | intro m hm =>
          cases geom_aux m k with
          | intro c hc =>
            -- `2 ^ p = m * c + 1` where `m = 2 ^ d - 1`
            have hp : 2 ^ p = m * c + 1 := by
              rw [hk, two_pow_mul_aux, hm, hc]
            have hs : 2 ^ p - 1 = m * c := by
              rw [hp]; rfl
            cases hd m ⟨c, hs⟩ with
            | inl h1 =>
              left
              apply two_pow_inj_aux
              rw [hm, h1]
            | inr h1 =>
              right
              apply two_pow_inj_aux
              rw [hm, h1, hs, hp]

/-- info: 'if_2_p_1_is_prime_then_p_is_prime' does not depend on any axioms -/
#guard_msgs in
#print axioms if_2_p_1_is_prime_then_p_is_prime
