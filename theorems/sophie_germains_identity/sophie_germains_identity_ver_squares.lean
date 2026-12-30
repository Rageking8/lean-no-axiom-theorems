/-! ### Nat lemmas that core proves with `propext`, reproved without it -/

theorem sg_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem sg_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← sg_mul_assoc, Nat.mul_comm a, sg_mul_assoc]

/-- Expands and sorts one side of an equation. -/
macro "sg_norm" : conv => `(conv| simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_one,
  Nat.mul_add, sg_mul_left_comm, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm])

/-- Normalizes each side separately, since `simp` closing `a = a` itself uses `propext`. -/
macro "sg_ring" : tactic => `(tactic| ((conv => lhs; sg_norm); (conv => rhs; sg_norm)))

/-! ### The identity over Nat, with `d = |a - b|` -/

/-- `(a - b)² + 2ab = a² + b²` -/
theorem sg_sq (a b d : Nat) (h : a = d + b ∨ b = d + a) :
    d * d + (a * b + a * b) = a * a + b * b := by
  rcases h with rfl | rfl <;> sg_ring

theorem sg_core (a b s d : Nat) (hs : s = a + b) (h : a = d + b ∨ b = d + a) :
    a ^ 4 + 4 * b ^ 4 = (s ^ 2 + b ^ 2) * (d ^ 2 + b ^ 2) := by
  subst hs
  have h₁ := sg_sq a b d h
  have h₂ := sg_sq (a * a) (b * b) (d * (a + b))
    (h.imp (by rintro rfl; sg_ring) (by rintro rfl; sg_ring))
  calc a ^ 4 + 4 * b ^ 4
    _ = d * (a + b) * (d * (a + b)) + (a * a * (b * b) + a * a * (b * b))
        + (b ^ 4 + b ^ 4 + b ^ 4) := by
      rw [h₂, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]; sg_ring
    _ = d * (a + b) * (d * (a + b)) + b * b * (a * a + b * b + (d * d + (a * b + a * b)))
        + b ^ 4 := by rw [h₁]; sg_ring
    _ = _ := by sg_ring

/-! ### From Int to Nat via absolute values -/

theorem sg_snn (m n : Nat) :
    m = (Int.subNatNat m n).natAbs + n ∨ n = (Int.subNatNat m n).natAbs + m := by
  induction m generalizing n with
  | zero => cases n <;> first | exact .inl rfl | exact .inr rfl
  | succ m ih =>
    unfold Int.subNatNat
    cases n with
    | zero => rw [Nat.zero_sub]; exact .inl rfl
    | succ n =>
      rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
      exact (ih n).imp (congrArg Nat.succ) (congrArg Nat.succ)

theorem sg_pow2 : ∀ a : Int, a ^ 2 = Int.ofNat (a.natAbs ^ 2)
  | .ofNat _ | .negSucc _ => rfl

theorem sg_pow4 : ∀ a : Int, a ^ 4 = Int.ofNat (a.natAbs ^ 4)
  | .ofNat _ | .negSucc _ => rfl

theorem sg_nat : ∀ x y : Int, x.natAbs ^ 4 + 4 * y.natAbs ^ 4 =
    ((x + y).natAbs ^ 2 + y.natAbs ^ 2) * ((x - y).natAbs ^ 2 + y.natAbs ^ 2)
  | .ofNat m, .ofNat 0 => sg_core m 0 m m rfl (.inl rfl)
  | .negSucc m, .ofNat 0 => sg_core (m + 1) 0 (m + 1) (m + 1) rfl (.inl rfl)
  | .ofNat m, .ofNat (n + 1) => sg_core m (n + 1) _ _ rfl (sg_snn m (n + 1))
  | .ofNat m, .negSucc n =>
    (sg_core m (n + 1) _ _ rfl (sg_snn m (n + 1))).trans (Nat.mul_comm _ _)
  | .negSucc m, .ofNat (n + 1) =>
    (sg_core (m + 1) (n + 1) _ _ (congrArg Nat.succ (Nat.succ_add m n).symm)
      (sg_snn (n + 1) (m + 1)).symm).trans (Nat.mul_comm _ _)
  | .negSucc m, .negSucc n =>
    sg_core (m + 1) (n + 1) _ _ (congrArg Nat.succ (Nat.succ_add m n).symm)
      (sg_snn (n + 1) (m + 1)).symm

theorem sophie_germains_identity_ver_squares (x y : Int) :
    x ^ 4 + 4 * y ^ 4 = ((x + y) ^ 2 + y ^ 2) *
      ((x - y) ^ 2 + y ^ 2) := by
  rw [sg_pow4 x, sg_pow4 y, sg_pow2 (x + y), sg_pow2 (x - y), sg_pow2 y]
  exact congrArg Int.ofNat (sg_nat x y)

/-- info: 'sophie_germains_identity_ver_squares' does not depend on any axioms -/
#guard_msgs in
#print axioms sophie_germains_identity_ver_squares
