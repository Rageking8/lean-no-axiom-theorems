namespace AxiomFreeBezout

/-- `n = m + (n - m)` for `m ≤ n` (the core version uses `propext`). -/
theorem add_sub_cancel : ∀ (m n : Nat), m ≤ n → n = m + (n - m)
  | 0, n, _ => (Nat.zero_add n).symm
  | m + 1, 0, h => absurd h (Nat.not_succ_le_zero m)
  | m + 1, n + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_add]
    exact congrArg Nat.succ (add_sub_cancel m n (Nat.le_of_succ_le_succ h))

theorem modCore_go_spec (m : Nat) (hm : 0 < m) :
    ∀ (fuel n : Nat) (h : n < fuel), ∃ q, n = m * q + Nat.modCore.go m hm fuel n h
  | 0, n, h => absurd h (Nat.not_lt_zero n)
  | fuel + 1, n, h => by
    show ∃ q, n = m * q + dite (m ≤ n) _ _
    cases Nat.decLe m n with
    | isFalse _ => exact ⟨0, (Nat.zero_add n).symm⟩
    | isTrue hle =>
      have ⟨q, hq⟩ := modCore_go_spec m hm fuel (n - m) (Nat.div_rec_fuel_lemma hm hle h)
      refine ⟨q + 1, (add_sub_cancel m n hle).trans ?_⟩
      refine (congrArg (m + ·) hq).trans ?_
      show m + (m * q + _) = (m * q + m) + _
      rw [← Nat.add_assoc, Nat.add_comm m (m * q)]
      rfl

theorem modCore_spec (n m : Nat) : ∃ q, n = m * q + Nat.modCore n m := by
  delta Nat.modCore
  show ∃ q, n = m * q + dite (0 < m) _ _
  cases Nat.decLt 0 m with
  | isTrue h => exact modCore_go_spec m h _ n _
  | isFalse _ => exact ⟨0, (Nat.zero_add n).symm⟩

theorem mod_spec (m : Nat) : ∀ n : Nat, ∃ q, n = m * q + n % m
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    show ∃ q, n + 1 = m * q + ite (m ≤ n + 1) (Nat.modCore (n + 1) m) (n + 1)
    cases Nat.decLe m (n + 1) with
    | isTrue _ => exact modCore_spec (n + 1) m
    | isFalse _ => exact ⟨0, (Nat.zero_add _).symm⟩

/-- Bézout's identity over `Nat`, with the negative term moved across the equation. -/
def NatBezout (m n g : Nat) : Prop :=
  (∃ x y, m * x = n * y + g) ∨ (∃ x y, n * y = m * x + g)

theorem natBezout_step {m n r q g : Nat} (hn : n = m * q + r) :
    NatBezout r m g → NatBezout m n g := by
  have key : ∀ x, n * x = m * (q * x) + r * x := fun x => by
    rw [hn, Nat.mul_comm, Nat.left_distrib, Nat.mul_comm x r, Nat.mul_comm q x,
      Nat.mul_comm x (m * q), Nat.mul_comm x q]
    refine congrArg (· + r * x) ?_
    induction x with
    | zero => rfl
    | succ x ih =>
      show m * q * x + m * q = m * (q * x + q)
      rw [ih, Nat.left_distrib]
  intro h
  cases h with
  | inl h =>
    have ⟨x, y, h⟩ := h
    exact .inr ⟨q * x + y, x, by rw [key, h, Nat.left_distrib, Nat.add_assoc]⟩
  | inr h =>
    have ⟨x, y, h⟩ := h
    exact .inl ⟨q * x + y, x, by rw [key, Nat.left_distrib, h, Nat.add_assoc]⟩

/-- Induction principle for `WellFounded.Nat.fix`, avoiding `funext` (hence `Quot.sound`). -/
theorem fix_induct {α : Sort u} {motive : α → Sort v} (h : α → Nat)
    (F : (x : α) → ((y : α) → InvImage (· < ·) h y x → motive y) → motive x)
    (C : (x : α) → motive x → Prop)
    (step : ∀ x g, (∀ y hy, C y (g y hy)) → C x (F x g)) (x : α) :
    C x (WellFounded.Nat.fix h F x) := by
  have go : ∀ fuel x hx, C x (WellFounded.Nat.fix.go h F fuel x hx) := by
    intro fuel
    induction fuel with
    | zero => exact fun x hx => absurd hx (Nat.not_lt_zero _)
    | succ fuel ih => exact fun x hx => step x _ fun y _ => ih y _
  delta WellFounded.Nat.fix
  show C x (Nat.rec _ _ (WellFounded.Nat.eager (h x + 1)) x)
  generalize WellFounded.Nat.eager (h x + 1) = fuel
  induction fuel generalizing x with
  | zero => exact go _ x _
  | succ fuel ih => exact step x _ fun y _ => ih y

theorem nat_bezout (m n : Nat) : NatBezout m n (Nat.gcd m n) := by
  delta Nat.gcd Nat.gcd._unary
  refine fix_induct (α := (_ : Nat) ×' Nat) (motive := fun _ => Nat) _ _
    (fun p g => NatBezout p.1 p.2 g) ?_ ⟨m, n⟩
  intro ⟨m, n⟩ g ih
  show NatBezout m n (@dite _ (m = 0) (Nat.decEq m 0) _ _)
  cases Nat.decEq m 0 with
  | isTrue h => exact .inr ⟨0, 1, (Nat.mul_one n).trans (Nat.zero_add n).symm⟩
  | isFalse h =>
    have ⟨q, hq⟩ := mod_spec m n
    exact natBezout_step hq (ih ⟨n % m, m⟩ _)

theorem subNatNat_add (k g : Nat) : Int.subNatNat (k + g) k = (g : Int) := by
  have h₁ : k - (k + g) = 0 := by
    induction k with
    | zero => exact Nat.zero_sub _
    | succ k ih => rw [Nat.succ_add, Nat.succ_sub_succ]; exact ih
  have h₂ : k + g - k = g := by
    induction k with
    | zero => exact Nat.zero_add g
    | succ k ih =>
      rw [Nat.succ_add, Nat.succ_sub_succ]
      exact ih (by rw [Nat.succ_add, Nat.succ_sub_succ] at h₁; exact h₁)
  unfold Int.subNatNat
  rw [h₁, h₂]
  rfl

theorem add_negOfNat (g : Nat) : ∀ k : Nat, ((k + g : Nat) : Int) + Int.negOfNat k = g
  | 0 => congrArg Int.ofNat (Nat.zero_add g)
  | k + 1 => subNatNat_add (k + 1) g

theorem negOfNat_add (g : Nat) : ∀ k : Nat, Int.negOfNat k + ((k + g : Nat) : Int) = g
  | 0 => congrArg Int.ofNat ((Nat.zero_add _).trans (Nat.zero_add g))
  | k + 1 => subNatNat_add (k + 1) g

/-- Any natural multiple of `|a|` is an integer multiple of `a`. -/
theorem mul_pos_coeff (a : Int) (x : Nat) : ∃ z : Int, a * z = (a.natAbs * x : Nat) :=
  match a, x with
  | .ofNat _, x => ⟨x, rfl⟩
  | .negSucc _, 0 => ⟨0, rfl⟩
  | .negSucc _, x + 1 => ⟨.negSucc x, rfl⟩

/-- Any negated natural multiple of `|a|` is an integer multiple of `a`. -/
theorem mul_neg_coeff (a : Int) (x : Nat) : ∃ z : Int, a * z = Int.negOfNat (a.natAbs * x) :=
  match a, x with
  | .ofNat _, 0 => ⟨0, rfl⟩
  | .ofNat _, x + 1 => ⟨.negSucc x, rfl⟩
  | .negSucc _, x => ⟨x, rfl⟩

end AxiomFreeBezout

open AxiomFreeBezout in
theorem bezouts_identity_ver_int_gcd (a b : Int) :
    ∃ x y : Int, a * x + b * y = Int.gcd a b := by
  cases nat_bezout a.natAbs b.natAbs with
  | inl h =>
    have ⟨x, y, h⟩ := h
    have ⟨x', hx⟩ := mul_pos_coeff a x
    have ⟨y', hy⟩ := mul_neg_coeff b y
    exact ⟨x', y', by rw [hx, hy, h]; exact add_negOfNat _ _⟩
  | inr h =>
    have ⟨x, y, h⟩ := h
    have ⟨x', hx⟩ := mul_neg_coeff a x
    have ⟨y', hy⟩ := mul_pos_coeff b y
    exact ⟨x', y', by rw [hx, hy, h]; exact negOfNat_add _ _⟩

/-- info: 'bezouts_identity_ver_int_gcd' does not depend on any axioms -/
#guard_msgs in
#print axioms bezouts_identity_ver_int_gcd
