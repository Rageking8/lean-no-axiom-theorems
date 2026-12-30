def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-! Several core lemmas (`Nat.add_left_cancel`, `Nat.dvd_add`, ...) depend on
`propext`, so we prove axiom-free versions directly. -/

theorem add_left_cancel' {a b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero => rwa [Nat.zero_add, Nat.zero_add] at h
  | succ a ih => exact ih (Nat.succ.inj (by rwa [Nat.succ_add, Nat.succ_add] at h))

theorem dvd_add' {g a b : Nat} : g ∣ a → g ∣ b → g ∣ a + b
  | ⟨x, hx⟩, ⟨y, hy⟩ => ⟨x + y, by rw [Nat.mul_add, hx, hy]⟩

theorem dvd_of_dvd_add {p a b : Nat} : p ∣ a → p ∣ a + b → p ∣ b
  | ⟨x, hx⟩, ⟨y, hy⟩ => by
    rw [hx] at hy
    cases Nat.le_total x y with
    | inl hle =>
      obtain ⟨z, rfl⟩ := Nat.exists_add_eq_of_le hle
      exact ⟨z, add_left_cancel' (hy.trans (Nat.mul_add p x z))⟩
    | inr hle =>
      have h : p * x + b ≤ p * x + 0 := hy ▸ Nat.mul_le_mul_left p hle
      exact ⟨0, add_left_cancel' (Nat.le_antisymm h (Nat.le_add_right _ _))⟩

/-- Euclid's algorithm by subtraction: some common divisor `g` of `a` and `b`
satisfies `p ∣ n * g`. -/
theorem exists_common_dvd (p n : Nat) : ∀ a b : Nat, p ∣ n * a → p ∣ n * b →
    ∃ g, g ∣ a ∧ g ∣ b ∧ p ∣ n * g
  | 0, b, _, hb => ⟨b, ⟨0, rfl⟩, ⟨1, (Nat.mul_one b).symm⟩, hb⟩
  | a + 1, b, ha, hb => by
    cases Nat.lt_or_ge b (a + 1) with
    | inl hlt =>
      obtain ⟨g, hgb, hga, hg⟩ := exists_common_dvd p n b (a + 1) hb ha
      exact ⟨g, hga, hgb, hg⟩
    | inr hle =>
      obtain ⟨c, hc⟩ := Nat.exists_add_eq_of_le hle
      rw [← hc, Nat.mul_add] at hb
      obtain ⟨g, hga, hgc, hg⟩ := exists_common_dvd p n (a + 1) c ha (dvd_of_dvd_add ha hb)
      exact ⟨g, hga, hc ▸ dvd_add' hga hgc, hg⟩
termination_by a b => a + (a + b)
decreasing_by
  · rw [Nat.add_comm b (a + 1)]
    exact Nat.add_lt_add_right hlt _
  · exact Nat.add_lt_add_left (hc ▸ Nat.lt_add_of_pos_left a.succ_pos) _

theorem euclids_lemma (p m n : Nat) (h : IsPrime p) :
    p ∣ m * n → p ∣ m ∨ p ∣ n := by
  intro hmn
  rw [Nat.mul_comm] at hmn
  obtain ⟨g, hgm, hgp, hg⟩ := exists_common_dvd p n m p hmn (Nat.dvd_mul_left p n)
  cases h.2 g hgp with
  | inl h1 => exact .inr (by rwa [h1, Nat.mul_one] at hg)
  | inr hp => exact .inl (hp ▸ hgm)

/-- info: 'euclids_lemma' does not depend on any axioms -/
#guard_msgs in
#print axioms euclids_lemma
