def IntGcd (a b : Int) : Nat :=
  go a.natAbs a.natAbs b.natAbs
where
  go : Nat → Nat → Nat → Nat
    | 0,        _,     b => b
    | _ + 1,    0,     b => b
    | fuel + 1, a + 1, b => go fuel (b % (a + 1)) (a + 1)

/-! Everything is proved from axiom-free lemmas only. Many familiar core lemmas
(`Nat.div_add_mod`, `Nat.add_sub_cancel`, `Int.add_comm`, ...) depend on `propext`,
so small replacements are proved here. -/

theorem my_add_sub_cancel_left (k : Nat) : ∀ m, m + k - m = k
  | 0 => k.zero_add
  | m + 1 => by rw [Nat.succ_add, Nat.succ_sub_succ, my_add_sub_cancel_left k m]

/-- Bézout's identity over `Nat`, with the negative term moved across the equation. -/
def NatBezout (m n g : Nat) : Prop :=
  ∃ x y, m * x = g + n * y ∨ n * y = g + m * x

theorem natBezout_add {m k g : Nat} : NatBezout m k g → NatBezout m (m + k) g
  | ⟨x, y, h⟩ => ⟨y + x, y, by
    rw [Nat.mul_comm (m + k), Nat.mul_add, Nat.mul_add, Nat.mul_comm y, Nat.mul_comm y]
    exact h.imp (by rw [·, Nat.add_left_comm]) (by rw [·, Nat.add_left_comm])⟩

/-- Undoes the repeated subtraction underlying `%`. -/
theorem natBezout_of_modCore_go {m g : Nat} (hm : 0 < m) : ∀ fuel n h,
    NatBezout m (Nat.modCore.go m hm fuel n h) g → NatBezout m n g
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, n, _ => show NatBezout m (dite (m ≤ n) _ _) g → _ from
    match Nat.decLe m n with
    | .isFalse _ => id
    | .isTrue hle => fun H => by
      obtain ⟨k, rfl⟩ := Nat.exists_add_eq_of_le hle
      exact natBezout_add (my_add_sub_cancel_left k m ▸ natBezout_of_modCore_go hm fuel _ _ H)

theorem natBezout_of_mod {a g : Nat} :
    ∀ n, NatBezout (a + 1) (n % (a + 1)) g → NatBezout (a + 1) n g
  | 0 => id
  | n + 1 => show NatBezout _ (ite (a + 1 ≤ n + 1) _ _) g → _ from
    match Nat.decLe (a + 1) (n + 1) with
    | .isFalse _ => id
    | .isTrue _ => by with_unfolding_all exact natBezout_of_modCore_go a.succ_pos _ _ _

theorem natBezout_go : ∀ fuel a b, a ≤ fuel → NatBezout a b (IntGcd.go fuel a b)
  | 0, 0, b, _ | _ + 1, 0, b, _ => ⟨0, 1, .inr b.mul_one⟩
  | 0, _ + 1, _, h => absurd h (Nat.not_succ_le_zero _)
  | fuel + 1, a + 1, b, h =>
    have ⟨x, y, e⟩ := natBezout_go fuel (b % (a + 1)) (a + 1)
      (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.mod_lt b a.succ_pos) h))
    natBezout_of_mod b ⟨y, x, e.symm⟩

/-- `|a| * n` and `-(|a| * n)` are integer multiples of `a`. -/
theorem exists_mul (n : Nat) : ∀ a : Int,
    (∃ x, a * x = (a.natAbs * n : Nat)) ∧ ∃ x, a * x = Int.negOfNat (a.natAbs * n)
  | .ofNat m => ⟨⟨n, rfl⟩, _, Int.ofNat_mul_negOfNat m n⟩
  | .negSucc m => ⟨⟨_, Int.negSucc_mul_negOfNat m n⟩, n, rfl⟩

theorem subNatNat_cancel (g : Nat) : ∀ m, Int.subNatNat (g + m) m = g
  | 0 => Int.subNatNat_of_sub_eq_zero g.zero_sub
  | m + 1 => by
    rw [Int.subNatNat, ← Nat.add_assoc, Nat.succ_sub_succ, Nat.succ_sub_succ]
    exact subNatNat_cancel g m

theorem add_negOfNat_cancel (g : Nat) : ∀ m : Nat,
    ((g + m : Nat) : Int) + Int.negOfNat m = g ∧ Int.negOfNat m + (g + m : Nat) = g
  | 0 => ⟨rfl, congrArg Int.ofNat g.zero_add⟩
  | m + 1 => ⟨subNatNat_cancel g (m + 1), subNatNat_cancel g (m + 1)⟩

theorem bezouts_identity_ver_custom_gcd (a b : Int) :
    ∃ x y : Int, a * x + b * y = IntGcd a b := by
  have ⟨x, y, h⟩ := natBezout_go a.natAbs a.natAbs b.natAbs (Nat.le_refl _)
  have ⟨⟨x₁, hx₁⟩, x₂, hx₂⟩ := exists_mul x a
  have ⟨⟨y₁, hy₁⟩, y₂, hy₂⟩ := exists_mul y b
  exact h.elim (fun h => ⟨x₁, y₂, by rw [hx₁, hy₂, h]; exact (add_negOfNat_cancel _ _).1⟩)
    fun h => ⟨x₂, y₁, by rw [hx₂, hy₁, h]; exact (add_negOfNat_cancel _ _).2⟩

/-- info: 'bezouts_identity_ver_custom_gcd' does not depend on any axioms -/
#guard_msgs in
#print axioms bezouts_identity_ver_custom_gcd
