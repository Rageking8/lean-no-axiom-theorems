def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Core's `Nat.pow_add` uses `propext`, so we reprove the case we need. -/
theorem two_pow_add_aux (a : Nat) : ∀ b : Nat, 2 ^ (a + b) = 2 ^ a * 2 ^ b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    rw [← Nat.add_assoc, Nat.pow_succ, Nat.pow_succ, two_pow_add_aux a b,
      Nat.mul_two, Nat.mul_two, Nat.mul_add]

/-- `2 ^ d - 1` divides `2 ^ (d * k) - 1`, stated with `m = 2 ^ d - 1`. -/
theorem geom_aux {d m : Nat} (hm : 2 ^ d = m + 1) :
    ∀ k : Nat, ∃ c, 2 ^ (d * k) = m * c + 1
  | 0 => ⟨0, rfl⟩
  | k + 1 =>
    let ⟨c, hc⟩ := geom_aux hm k
    ⟨m * c + 1 + c, by
      rw [Nat.mul_succ, two_pow_add_aux, hc, hm, Nat.mul_succ,
        Nat.mul_comm _ m, Nat.mul_add m _ c, Nat.add_assoc]⟩

/-- `n ↦ 2 ^ n - 1` is injective. -/
theorem two_pow_sub_one_inj_aux {a b : Nat} (h : 2 ^ a - 1 = 2 ^ b - 1) : a = b :=
  have h := Nat.sub_one_cancel (Nat.two_pow_pos a) (Nat.two_pow_pos b) h
  have le {a b : Nat} (h : 2 ^ a = 2 ^ b) : a ≤ b := Nat.le_of_not_lt fun hlt =>
    Nat.not_le_of_lt (Nat.pow_lt_pow_succ (Nat.lt_succ_self 1))
      (h ▸ Nat.pow_le_pow_right (Nat.succ_pos 1) hlt)
  Nat.le_antisymm (le h) (le h.symm)

theorem if_2_pow_p_sub_1_is_prime_then_p_is_prime (p : Nat)
    (h : IsPrime (2 ^ p - 1)) : IsPrime p := by
  refine ⟨?_, fun d ⟨k, hk⟩ => ?_⟩
  · match p, h.1 with
    | 0, h2 | 1, h2 => exact absurd h2 (by decide)
    | n + 2, _ => exact Nat.le_add_left 2 n
  · have ⟨c, hc⟩ := geom_aux
      (Nat.sub_one_add_one_eq_of_pos (Nat.two_pow_pos d)).symm k
    exact (h.2 (2 ^ d - 1) ⟨c, by rw [hk, hc]; rfl⟩).imp
      (two_pow_sub_one_inj_aux (b := 1)) two_pow_sub_one_inj_aux

/-- info: 'if_2_pow_p_sub_1_is_prime_then_p_is_prime' does not depend on any axioms -/
#guard_msgs in
#print axioms if_2_pow_p_sub_1_is_prime_then_p_is_prime
