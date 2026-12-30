namespace SG

theorem add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c, Nat.mul_comm c]

theorem mul_assoc (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, mul_assoc a b c]

theorem mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, Nat.mul_comm a, mul_assoc]

theorem four_mul (a : Nat) : 4 * a = 2 * a + 2 * a := add_mul 2 2 a

theorem add_right_cancel {a b : Nat} : ∀ c, a + c = b + c → a = b
  | 0, h => h
  | c + 1, h => add_right_cancel c (Nat.succ.inj h)

/-- Proves a polynomial identity over `Nat`: expand both sides, then sort factors and summands.
`conv` handles each side separately, as closing the goal with `simp` would use `propext`. -/
macro "nat_ring" : tactic => `(tactic| conv => congr <;>
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.two_mul, four_mul, add_mul,
    Nat.mul_add] <;>
  simp only [mul_assoc, Nat.mul_comm, mul_left_comm, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm])

/-- The identity over `Nat`, with `w` standing for `a² - 2ab + 2b²`. -/
theorem core (a b : Nat) : ∃ w, a ^ 2 + 2 * b ^ 2 = 2 * a * b + w ∧
    a ^ 4 + 4 * b ^ 4 = (a ^ 2 + 2 * a * b + 2 * b ^ 2) * w := by
  have ⟨w, h⟩ : ∃ w, a ^ 2 + 2 * b ^ 2 = 2 * a * b + w := by
    -- `w = b² + (a - b)²`, whichever of `a` and `b` is larger
    cases Nat.le_total a b <;>
    · obtain ⟨k, h⟩ := Nat.exists_add_eq_of_le ‹_›
      exact ⟨b ^ 2 + k ^ 2, by subst h; nat_ring⟩
  refine ⟨w, h, add_right_cancel ((2 * a * b) ^ 2) ?_⟩
  calc
    _ = (a ^ 2 + 2 * b ^ 2) ^ 2 := by nat_ring
    _ = (2 * a * b + w) ^ 2 := by rw [h]
    _ = (2 * a * b + w + 2 * a * b) * w + (2 * a * b) ^ 2 := by nat_ring
    _ = _ := by rw [← h, Nat.add_right_comm]

theorem succ_sub_succ (s v : Nat) :
    Int.ofNat (s + 1) - Int.ofNat (v + 1) = Int.ofNat s - Int.ofNat v := by
  show Int.subNatNat _ _ = _
  rw [Int.subNatNat, Nat.succ_sub_succ, Nat.succ_sub_succ]
  cases v
  · rw [Nat.zero_sub]; rfl
  · rfl

theorem add_sub_self (w : Nat) : ∀ v, Int.ofNat (v + w) - Int.ofNat v = Int.ofNat w
  | 0 => congrArg Int.ofNat (Nat.zero_add w)
  | v + 1 => by rw [Nat.succ_add, succ_sub_succ, add_sub_self w v]

theorem sub_add (t : Nat) : ∀ s v,
    Int.ofNat s - Int.ofNat v + Int.ofNat t = Int.ofNat (s + t) - Int.ofNat v
  | _, 0 => rfl
  | 0, _ + 1 => by rw [Nat.zero_add]; rfl
  | s + 1, v + 1 => by rw [Nat.succ_add, succ_sub_succ, succ_sub_succ, sub_add t s v]

theorem same (a b : Nat) : Int.ofNat (a ^ 4 + 4 * b ^ 4) =
    (Int.ofNat (a ^ 2) + Int.ofNat (2 * a * b) + Int.ofNat (2 * b ^ 2)) *
      (Int.ofNat (a ^ 2) - Int.ofNat (2 * a * b) + Int.ofNat (2 * b ^ 2)) := by
  have ⟨w, h, e⟩ := core a b
  rw [sub_add, h, add_sub_self, e]; rfl

theorem opp (a b : Nat) : Int.ofNat (a ^ 4 + 4 * b ^ 4) =
    (Int.ofNat (a ^ 2) + -Int.ofNat (2 * a * b) + Int.ofNat (2 * b ^ 2)) *
      (Int.ofNat (a ^ 2) - -Int.ofNat (2 * a * b) + Int.ofNat (2 * b ^ 2)) := by
  have ⟨w, h, e⟩ := core a b
  rw [← Int.sub_eq_add_neg, sub_add, h, add_sub_self, Int.sub_eq_add_neg, Int.neg_neg, e,
    Nat.mul_comm]; rfl

end SG

theorem sophie_germains_identity_ver_expanded (x y : Int) :
    x ^ 4 + 4 * y ^ 4 = (x ^ 2 + 2 * x * y + 2 * y ^ 2) *
      (x ^ 2 - 2 * x * y + 2 * y ^ 2) := by
  match x, y with
  | .ofNat a, .ofNat b => exact SG.same a b
  | .ofNat a, .negSucc b => exact SG.opp a (b + 1)
  | .negSucc a, .ofNat b => exact SG.opp (a + 1) b
  | .negSucc a, .negSucc b => exact SG.same (a + 1) (b + 1)

/-- info: 'sophie_germains_identity_ver_expanded' does not depend on any axioms -/
#guard_msgs in
#print axioms sophie_germains_identity_ver_expanded
