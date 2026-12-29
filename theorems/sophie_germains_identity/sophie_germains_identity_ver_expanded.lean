namespace SG

theorem add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, Nat.mul_comm a b, mul_assoc]

theorem pow2 (a : Nat) : a ^ 2 = a * a := by
  show 1 * a * a = a * a
  rw [Nat.mul_comm 1 a, Nat.mul_one]

theorem pow4 (a : Nat) : a ^ 4 = a * (a * (a * a)) := by
  show a ^ 2 * a * a = _
  rw [pow2, mul_assoc, mul_assoc]

theorem two (a : Nat) : 2 * a = a + a := by
  rw [Nat.mul_comm]; show 0 + a + a = a + a; rw [Nat.add_comm 0 a]; rfl

theorem four (a : Nat) : 4 * a = a + (a + (a + a)) := by
  rw [Nat.mul_comm]; show 0 + a + a + a + a = _
  rw [Nat.add_comm 0 a, Nat.add_assoc, Nat.add_assoc]; rfl

theorem add_right_cancel {a b : Nat} (c : Nat) (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

/-- `2ab ≤ a² + 2b²`, with an explicit difference `w`. -/
theorem exists_diff (a b : Nat) : ∃ w, a ^ 2 + 2 * b ^ 2 = 2 * a * b + w := by
  cases Nat.le_total a b with
  | inl h =>
    obtain ⟨k, rfl⟩ := Nat.exists_add_eq_of_le h
    refine ⟨a * a + 2 * (a * k) + 2 * (k * k), ?_⟩
    simp only [pow2, two, add_mul, Nat.mul_add]
    conv => lhs; simp only [Nat.mul_add, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv => rhs; simp only [Nat.mul_add, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  | inr h =>
    obtain ⟨k, rfl⟩ := Nat.exists_add_eq_of_le h
    refine ⟨b * b + k * k, ?_⟩
    simp only [pow2, two, add_mul, Nat.mul_add]
    conv => lhs; simp only [Nat.mul_add, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv => rhs; simp only [Nat.mul_add, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- If `p + q = v + w` and `v² = 2pq`, then `p² + q² = (p + v + q) * w`. -/
theorem key (p q v w : Nat) (h : p + q = v + w) (hv : v * v = p * q + p * q) :
    p * p + q * q = (p + v + q) * w := by
  apply add_right_cancel (v * v)
  have e : p + v + q = v + w + v := by rw [Nat.add_right_comm, h]
  have l : p * p + q * q + v * v = (p + q) * (p + q) := by
    rw [hv]
    conv => lhs; simp only [Nat.mul_add, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv => rhs; simp only [Nat.mul_add, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [l, h, e]
  conv => lhs; simp only [Nat.mul_add, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  conv => rhs; simp only [Nat.mul_add, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The identity over `Nat`, with `w` standing for `a² - 2ab + 2b²`. -/
theorem core (a b : Nat) : ∃ w, a ^ 2 + 2 * b ^ 2 = 2 * a * b + w ∧
    a ^ 4 + 4 * b ^ 4 = (a ^ 2 + 2 * a * b + 2 * b ^ 2) * w := by
  obtain ⟨w, h⟩ := exists_diff a b
  refine ⟨w, h, ?_⟩
  rw [← key _ _ _ w h]
  · conv => lhs; simp only [pow2, pow4, two, four, add_mul, Nat.mul_add, mul_assoc, Nat.add_assoc]
    conv => rhs; simp only [pow2, pow4, two, four, add_mul, Nat.mul_add, mul_assoc, Nat.add_assoc]
  · conv => lhs; simp only [pow2, two, Nat.mul_add, mul_assoc, Nat.mul_comm, mul_left_comm]
    conv => rhs; simp only [pow2, two, Nat.mul_add, mul_assoc, Nat.mul_comm, mul_left_comm]

theorem sub_self_add (n w : Nat) : n - (n + w) = 0 := by
  induction n with
  | zero => exact Nat.zero_sub _
  | succ n ih => rw [Nat.succ_add, Nat.succ_sub_succ]; exact ih

theorem add_sub_self (n w : Nat) : (n + w) - n = w := by
  induction n with
  | zero => exact Nat.zero_add w
  | succ n ih => rw [Nat.succ_add, Nat.succ_sub_succ]; exact ih

theorem sub_eq (s v : Nat) : Int.ofNat s - Int.ofNat v = Int.subNatNat s v := by
  cases v with
  | zero => unfold Int.subNatNat; rw [Nat.zero_sub]; rfl
  | succ v => rfl

theorem sub_add (v s t w : Nat) (h : s + t = v + w) :
    Int.ofNat s - Int.ofNat v + Int.ofNat t = Int.ofNat w := by
  rw [sub_eq]
  induction v generalizing s with
  | zero =>
    unfold Int.subNatNat; rw [Nat.zero_sub]
    show Int.ofNat (s + t) = _
    rw [h, Nat.zero_add]
  | succ v ih =>
    cases s with
    | zero =>
      rw [Nat.zero_add] at h
      subst h
      show Int.subNatNat (v + 1 + w) (v + 1) = _
      unfold Int.subNatNat; rw [sub_self_add, add_sub_self]
    | succ s =>
      have e : Int.subNatNat (s + 1) (v + 1) = Int.subNatNat s v := by
        unfold Int.subNatNat; rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
      rw [e]
      apply ih
      rw [Nat.succ_add, Nat.succ_add] at h
      exact Nat.succ.inj h

theorem same (a b : Nat) : Int.ofNat (a ^ 4 + 4 * b ^ 4) =
    (Int.ofNat (a ^ 2) + Int.ofNat (2 * a * b) + Int.ofNat (2 * b ^ 2)) *
      (Int.ofNat (a ^ 2) - Int.ofNat (2 * a * b) + Int.ofNat (2 * b ^ 2)) := by
  obtain ⟨w, h1, h2⟩ := core a b
  rw [sub_add _ _ _ w h1, h2]; rfl

theorem opp (a b : Nat) : Int.ofNat (a ^ 4 + 4 * b ^ 4) =
    (Int.ofNat (a ^ 2) + -Int.ofNat (2 * a * b) + Int.ofNat (2 * b ^ 2)) *
      (Int.ofNat (a ^ 2) - -Int.ofNat (2 * a * b) + Int.ofNat (2 * b ^ 2)) := by
  obtain ⟨w, h1, h2⟩ := core a b
  have e : Int.ofNat (a ^ 2) + -Int.ofNat (2 * a * b) + Int.ofNat (2 * b ^ 2) = Int.ofNat w :=
    sub_add _ _ _ w h1
  rw [e, Int.sub_eq_add_neg, Int.neg_neg, h2, Nat.mul_comm]; rfl

end SG

theorem sophie_germains_identity_ver_expanded (x y : Int) :
    x ^ 4 + 4 * y ^ 4 = (x ^ 2 + 2 * x * y + 2 * y ^ 2) *
      (x ^ 2 - 2 * x * y + 2 * y ^ 2) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact SG.same a b
    | negSucc b => exact SG.opp a (b + 1)
  | negSucc a =>
    cases y with
    | ofNat b => exact SG.opp (a + 1) b
    | negSucc b => exact SG.same (a + 1) (b + 1)

/-- info: 'sophie_germains_identity_ver_expanded' does not depend on any axioms -/
#guard_msgs in
#print axioms sophie_germains_identity_ver_expanded
