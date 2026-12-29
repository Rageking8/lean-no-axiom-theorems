theorem nat_parity : ∀ n : Nat, ∃ k, n = k + k ∨ n = k + k + 1
  | 0 => ⟨0, .inl rfl⟩
  | n + 1 => match nat_parity n with
    | ⟨k, .inl h⟩ => ⟨k, .inr (congrArg Nat.succ h)⟩
    | ⟨k, .inr h⟩ => ⟨k + 1, .inl (h ▸ congrArg Nat.succ (Nat.succ_add k k).symm)⟩

theorem nat_even_ne_odd {a b : Nat} (h : 2 * a = 2 * b + 1) : False := by
  cases Nat.lt_or_ge b a with
  | _ l => exact Nat.lt_irrefl _ (h ▸ Nat.mul_le_mul_left 2 l)

/-- If `p² = 2m`, then `p = 2k` and `m = 2k²`. -/
theorem nat_halve {p m : Nat} (h : p * p = 2 * m) : ∃ k, p = k + k ∧ m = 2 * (k * k) := by
  obtain ⟨k, rfl | rfl⟩ := nat_parity p
  · rw [Nat.mul_add, ← Nat.two_mul, Nat.mul_comm (k + k), Nat.mul_add, ← Nat.two_mul] at h
    exact ⟨k, rfl, (Nat.eq_of_mul_eq_mul_left Nat.two_pos h).symm⟩
  · rw [Nat.mul_succ, Nat.mul_add, ← Nat.two_mul, Nat.add_succ, ← Nat.two_mul k,
      ← Nat.mul_add] at h
    exact (nat_even_ne_odd h.symm).elim

/-- Infinite descent, with `N` bounding `q`. -/
theorem nat_descent : ∀ N p q : Nat, q ≤ N → p * p = 2 * (q * q) → q = 0
  | 0, _, _, hq, _ => Nat.le_antisymm hq (Nat.zero_le _)
  | N + 1, _, _, hq, h => by
    obtain ⟨k, _, h1⟩ := nat_halve h
    obtain ⟨j, rfl, h2⟩ := nat_halve h1
    cases j with
    | zero => rfl
    | succ j =>
      have hj := Nat.le_trans (Nat.le_add_right _ j) (Nat.le_of_succ_le_succ hq)
      exact Nat.noConfusion (nat_descent N k (j + 1) hj h2)

theorem sqrt_two_irrational :
    ¬ ∃ p q : Nat, q ≠ 0 ∧ p ^ 2 = 2 * q ^ 2 := by
  intro ⟨p, q, hq, h⟩
  have sq (n : Nat) : n ^ 2 = n * n := congrArg (· * n) (Nat.one_mul n)
  exact hq (nat_descent q p q (Nat.le_refl q) (sq p ▸ sq q ▸ h))

/-- info: 'sqrt_two_irrational' does not depend on any axioms -/
#guard_msgs in
#print axioms sqrt_two_irrational
