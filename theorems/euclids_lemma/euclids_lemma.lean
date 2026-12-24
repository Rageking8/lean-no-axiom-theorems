/-
Checked using live.lean-lang.org
Nightly Testing (2026-12-23 without mathlib)

Lean version: 4.39.0-nightly-2026-12-23
Lean git hash: eaca62a86528b9a605694d55f5df39cf05b75bd0
-/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-! Several core lemmas (`Nat.add_mul`, `Nat.dvd_add`, `Nat.add_left_cancel`, ...)
depend on `propext`, so we prove axiom-free versions directly. -/

theorem add_left_cancel' {a b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

theorem mul_add' (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    show a * (b + c) + a = a * b + (a * c + a)
    rw [ih, Nat.add_assoc]

theorem add_mul' (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, mul_add', Nat.mul_comm c a, Nat.mul_comm c b]

theorem dvd_add' {g a b : Nat} (h₁ : g ∣ a) (h₂ : g ∣ b) : g ∣ a + b := by
  cases h₁ with
  | intro x hx =>
    cases h₂ with
    | intro y hy => exact ⟨x + y, by rw [mul_add', ← hx, ← hy]⟩

/-- If `p ∣ a * n` and `p ∣ (a + c) * n`, then `p ∣ c * n`. -/
theorem dvd_mul_of_dvd_add_mul (p a c n : Nat)
    (h₁ : p ∣ a * n) (h₂ : p ∣ (a + c) * n) : p ∣ c * n := by
  cases h₁ with
  | intro x hx =>
    cases h₂ with
    | intro y hy =>
      rw [add_mul', hx] at hy
      -- hy : p * x + c * n = p * y
      cases Nat.le_total x y with
      | inl hle =>
        cases Nat.exists_add_eq_of_le hle with
        | intro z hz =>
          rw [← hz, mul_add'] at hy
          exact ⟨z, add_left_cancel' hy⟩
      | inr hle =>
        have h3 : p * x + c * n ≤ p * x + 0 := hy ▸ Nat.mul_le_mul_left p hle
        exact ⟨0, add_left_cancel' (Nat.le_antisymm h3 (Nat.le_add_right _ _))⟩

/-- Euclid's algorithm by subtraction: some common divisor `g` of `a` and `b`
satisfies `p ∣ g * n`. The number `k` bounds the recursion. -/
theorem exists_common_dvd (p n : Nat) : ∀ k a b : Nat, a + b ≤ k →
    p ∣ a * n → p ∣ b * n → ∃ g, g ∣ a ∧ g ∣ b ∧ p ∣ g * n := by
  intro k
  induction k with
  | zero =>
    intro a b hk ha _
    have h0 : a + b = 0 := Nat.le_antisymm hk (Nat.zero_le _)
    have hb : b = 0 := Nat.le_antisymm (h0 ▸ Nat.le_add_left b a) (Nat.zero_le _)
    exact ⟨a, ⟨1, (Nat.mul_one a).symm⟩, ⟨0, hb⟩, ha⟩
  | succ k ih =>
    intro a b hk ha hb
    cases a with
    | zero => exact ⟨b, ⟨0, rfl⟩, ⟨1, (Nat.mul_one b).symm⟩, hb⟩
    | succ a =>
      cases b with
      | zero => exact ⟨a + 1, ⟨1, (Nat.mul_one _).symm⟩, ⟨0, rfl⟩, ha⟩
      | succ b =>
        cases Nat.le_total (a + 1) (b + 1) with
        | inl hle =>
          cases Nat.exists_add_eq_of_le hle with
          | intro c hc =>
            rw [← hc] at hk hb ⊢
            have hlt : (a + 1) + c < (a + 1) + ((a + 1) + c) :=
              Nat.lt_add_of_pos_left (Nat.succ_pos a)
            cases ih (a + 1) c (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hk)) ha
                (dvd_mul_of_dvd_add_mul p (a + 1) c n ha hb) with
            | intro g hg => exact ⟨g, hg.1, dvd_add' hg.1 hg.2.1, hg.2.2⟩
        | inr hle =>
          cases Nat.exists_add_eq_of_le hle with
          | intro c hc =>
            rw [← hc] at hk ha ⊢
            have hlt : c + (b + 1) < ((b + 1) + c) + (b + 1) := by
              rw [Nat.add_comm c (b + 1)]
              exact Nat.lt_add_of_pos_right (Nat.succ_pos b)
            cases ih c (b + 1) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hk))
                (dvd_mul_of_dvd_add_mul p (b + 1) c n hb ha) hb with
            | intro g hg => exact ⟨g, dvd_add' hg.2.1 hg.1, hg.2.1, hg.2.2⟩

theorem euclids_lemma (p m n : Nat) (h : IsPrime p) :
    p ∣ m * n → p ∣ m ∨ p ∣ n := by
  intro hmn
  cases exists_common_dvd p n (m + p) m p (Nat.le_refl _) hmn ⟨n, rfl⟩ with
  | intro g hg =>
    cases h.2 g hg.2.1 with
    | inl h1 =>
      right
      have h3 := hg.2.2
      rw [h1, Nat.one_mul] at h3
      exact h3
    | inr hp =>
      left
      exact hp ▸ hg.1

/-- info: 'euclids_lemma' does not depend on any axioms -/
#guard_msgs in
#print axioms euclids_lemma
