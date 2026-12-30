namespace AxiomFreeBezout

/-- `k + m - m = k` (the core version uses `propext`). -/
theorem add_sub_cancel (k : Nat) : ∀ m, k + m - m = k
  | 0 => rfl
  | m + 1 => (Nat.succ_sub_succ _ _).trans (add_sub_cancel k m)

/-- A property preserved by adding `m` lifts from `Nat.modCore.go m _ _ n _` to `n`. -/
theorem of_modCore_go {P : Nat → Prop} {m : Nat} (step : ∀ k, P k → P (k + m)) (hm : 0 < m) :
    ∀ fuel n h, P (Nat.modCore.go m hm fuel n h) → P n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, n, _ => show P (dite (m ≤ n) _ _) → P n from
    match Nat.decLe m n with
    | isFalse _ => id
    | isTrue hle => fun hP => by
      have ih := of_modCore_go step hm fuel (n - m) _ hP
      have ⟨k, hk⟩ := Nat.exists_add_eq_of_le hle
      rw [← hk, Nat.add_comm] at ih ⊢
      exact step k (add_sub_cancel k m ▸ ih)

/-- A property preserved by adding `m` lifts from `n % m` to `n`. -/
theorem of_mod {P : Nat → Prop} {m : Nat} (step : ∀ k, P k → P (k + m)) : ∀ n, P (n % m) → P n
  | 0 => id
  | n + 1 => by
    show P (ite (m ≤ n + 1) (Nat.modCore (n + 1) m) (n + 1)) → _
    delta Nat.modCore
    exact match Nat.decLe m (n + 1), Nat.decLt 0 m with
    | isTrue _, isTrue hm => of_modCore_go step hm _ _ _
    | isTrue _, isFalse _ | isFalse _, _ => id

/-- Bézout's identity over `Nat`, with the negative term moved across the equation. -/
def NatBezout (m n g : Nat) : Prop :=
  ∃ x y, m * x = g + n * y ∨ n * y = g + m * x

theorem natBezout_step {m g : Nat} (k : Nat) : NatBezout m k g → NatBezout m (k + m) g
  | ⟨x, y, h⟩ => by
    refine ⟨y + x, y, ?_⟩
    rw [Nat.mul_comm (k + m), Nat.mul_add, Nat.mul_add, Nat.mul_comm y, Nat.mul_comm y,
      Nat.add_comm (k * y)]
    exact h.imp (by rw [·, Nat.add_left_comm]) (by rw [·, Nat.add_left_comm])

/-- Induction principle for `WellFounded.Nat.fix`, avoiding `funext` (hence `Quot.sound`). -/
theorem fix_induct {α : Sort u} {motive : α → Sort v} (h : α → Nat)
    (F : (x : α) → ((y : α) → InvImage (· < ·) h y x → motive y) → motive x)
    (C : (x : α) → motive x → Prop)
    (step : ∀ x g, (∀ y hy, C y (g y hy)) → C x (F x g)) (x : α) :
    C x (WellFounded.Nat.fix h F x) := by
  have go fuel : ∀ x hx, C x (WellFounded.Nat.fix.go h F fuel x hx) :=
    fuel.rec (fun _ hx => absurd hx (Nat.not_lt_zero _)) fun _ ih x _ => step x _ fun y _ => ih y _
  delta WellFounded.Nat.fix
  show C x (Nat.rec _ _ (WellFounded.Nat.eager (h x + 1)) x)
  generalize WellFounded.Nat.eager (h x + 1) = fuel
  induction fuel generalizing x with
  | zero => exact go _ x _
  | succ _ ih => exact step x _ fun y _ => ih y

theorem nat_bezout (m n : Nat) : NatBezout m n (Nat.gcd m n) := by
  delta Nat.gcd Nat.gcd._unary
  refine fix_induct (α := (_ : Nat) ×' Nat) (motive := fun _ => Nat) _ _
    (fun p g => NatBezout p.1 p.2 g) (fun ⟨m, n⟩ g ih => ?_) ⟨m, n⟩
  show NatBezout m n (@dite _ (m = 0) (Nat.decEq m 0) _ _)
  exact match Nat.decEq m 0 with
  | isTrue _ => ⟨0, 1, .inr (Nat.mul_one n)⟩
  | isFalse _ =>
    have ⟨x, y, h⟩ := ih ⟨n % m, m⟩ _
    of_mod (P := (NatBezout m · _)) natBezout_step n ⟨y, x, h.symm⟩

theorem subNatNat_add (g : Nat) : ∀ k, Int.subNatNat (g + k) k = g
  | 0 => Int.subNatNat_of_sub_eq_zero (Nat.zero_sub g)
  | k + 1 => by
    delta Int.subNatNat
    rw [← Nat.add_assoc, Nat.succ_sub_succ, Nat.succ_sub_succ]
    exact subNatNat_add g k

theorem add_negOfNat_cancel (g : Nat) : ∀ k : Nat,
    ((g + k : Nat) : Int) + Int.negOfNat k = g ∧ Int.negOfNat k + ((g + k : Nat) : Int) = g
  | 0 => ⟨rfl, congrArg Int.ofNat (Nat.zero_add g)⟩
  | k + 1 => ⟨subNatNat_add g (k + 1), subNatNat_add g (k + 1)⟩

/-- Any natural multiple of `|a|`, and its negation, is an integer multiple of `a`. -/
theorem mul_coeff (x : Nat) : ∀ a : Int,
    (∃ z, a * z = (a.natAbs * x : Nat)) ∧ ∃ z, a * z = Int.negOfNat (a.natAbs * x)
  | .ofNat m => ⟨⟨x, rfl⟩, _, Int.ofNat_mul_negOfNat m x⟩
  | .negSucc m => ⟨⟨_, Int.negSucc_mul_negOfNat m x⟩, x, rfl⟩

end AxiomFreeBezout

open AxiomFreeBezout in
theorem bezouts_identity_ver_int_gcd (a b : Int) :
    ∃ x y : Int, a * x + b * y = Int.gcd a b := by
  have ⟨x, y, h⟩ := nat_bezout a.natAbs b.natAbs
  have ⟨⟨x₁, hx₁⟩, x₂, hx₂⟩ := mul_coeff x a
  have ⟨⟨y₁, hy₁⟩, y₂, hy₂⟩ := mul_coeff y b
  exact h.elim (fun h => ⟨x₁, y₂, by rw [hx₁, hy₂, h]; exact (add_negOfNat_cancel _ _).1⟩)
    fun h => ⟨x₂, y₁, by rw [hx₂, hy₁, h]; exact (add_negOfNat_cancel _ _).2⟩

/-- info: 'bezouts_identity_ver_int_gcd' does not depend on any axioms -/
#guard_msgs in
#print axioms bezouts_identity_ver_int_gcd
