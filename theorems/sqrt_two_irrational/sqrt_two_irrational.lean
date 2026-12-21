/-
Checked using live.lean-lang.org
Nightly Testing (2026-12-21 without mathlib)

Lean version: 4.39.0-nightly-2026-12-21
Lean git hash: e298474de5c646b6a527cd76f5c1588b7d55ae66
-/

theorem nat_succ_ne_zero (n : Nat) (h : Nat.succ n = 0) : False :=
  have e : True = False :=
    congrArg (fun m : Nat =>
      Nat.rec (motive := fun _ => Prop) False (fun _ _ => True) m) h
  Eq.mp e True.intro

theorem nat_succ_inj {a b : Nat} (h : Nat.succ a = Nat.succ b) : a = b :=
  congrArg Nat.pred h

theorem nat_zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem nat_succ_add (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg Nat.succ ih

theorem nat_add_assoc (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ c ih => exact congrArg Nat.succ ih

theorem nat_add_comm (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => exact (nat_zero_add a).symm
  | succ b ih => exact (congrArg Nat.succ ih).trans (nat_succ_add b a).symm

theorem nat_shuffle (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) :=
  calc (a + b) + (c + d)
    _ = a + (b + (c + d)) := nat_add_assoc a b (c + d)
    _ = a + ((b + c) + d) := congrArg (fun x : Nat => a + x) (nat_add_assoc b c d).symm
    _ = a + ((c + b) + d) := congrArg (fun x : Nat => a + (x + d)) (nat_add_comm b c)
    _ = a + (c + (b + d)) := congrArg (fun x : Nat => a + x) (nat_add_assoc c b d)
    _ = (a + c) + (b + d) := (nat_add_assoc a c (b + d)).symm

theorem nat_mul_dbl (n k : Nat) : n * (k + k) = n * k + n * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact
      calc n * ((k + 1) + (k + 1))
        _ = n * ((k + 1) + k) + n := rfl
        _ = n * ((k + k) + 1) + n :=
              congrArg (fun x : Nat => n * x + n) (nat_succ_add k k)
        _ = (n * (k + k) + n) + n := rfl
        _ = ((n * k + n * k) + n) + n := congrArg (fun x : Nat => (x + n) + n) ih
        _ = (n * k + n * k) + (n + n) := nat_add_assoc (n * k + n * k) n n
        _ = (n * k + n) + (n * k + n) := nat_shuffle (n * k) (n * k) n n
        _ = n * (k + 1) + n * (k + 1) := rfl

theorem nat_dbl_mul (k m : Nat) : (k + k) * m = k * m + k * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact
      calc (k + k) * (m + 1)
        _ = (k + k) * m + (k + k) := rfl
        _ = (k * m + k * m) + (k + k) := congrArg (fun x : Nat => x + (k + k)) ih
        _ = (k * m + k) + (k * m + k) := nat_shuffle (k * m) (k * m) k k
        _ = k * (m + 1) + k * (m + 1) := rfl

theorem nat_dbl_inj (a : Nat) : ∀ b : Nat, a + a = b + b → a = b := by
  induction a with
  | zero =>
    intro b
    cases b with
    | zero => intro _; rfl
    | succ b => intro h; exact False.elim (nat_succ_ne_zero ((b + 1) + b) h.symm)
  | succ a ih =>
    intro b
    cases b with
    | zero => intro h; exact False.elim (nat_succ_ne_zero ((a + 1) + a) h)
    | succ b =>
      intro h
      have h1 : (a + 1) + a = (b + 1) + b := nat_succ_inj h
      have h2 : Nat.succ (a + a) = Nat.succ (b + b) :=
        (nat_succ_add a a).symm.trans (h1.trans (nat_succ_add b b))
      exact congrArg Nat.succ (ih b (nat_succ_inj h2))

theorem nat_dbl_ne_odd (a : Nat) : ∀ b : Nat, a + a = (b + b) + 1 → False := by
  induction a with
  | zero => intro b h; exact nat_succ_ne_zero (b + b) h.symm
  | succ a ih =>
    intro b
    cases b with
    | zero =>
      intro h
      have h1 : (a + 1) + a = 0 := nat_succ_inj h
      exact nat_succ_ne_zero (a + a) ((nat_succ_add a a).symm.trans h1)
    | succ b =>
      intro h
      have h1 : (a + 1) + a = (b + 1) + (b + 1) := nat_succ_inj h
      have h2 : Nat.succ (a + a) = Nat.succ ((b + 1) + b) :=
        (nat_succ_add a a).symm.trans h1
      have h3 : a + a = (b + 1) + b := nat_succ_inj h2
      exact ih b (h3.trans (nat_succ_add b b))

theorem nat_parity (n : Nat) : (∃ k, n = k + k) ∨ (∃ k, n = (k + k) + 1) := by
  induction n with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ n ih =>
    cases ih with
    | inl h =>
      obtain ⟨k, hk⟩ := h
      exact Or.inr ⟨k, congrArg Nat.succ hk⟩
    | inr h =>
      obtain ⟨k, hk⟩ := h
      exact Or.inl ⟨k + 1, (congrArg Nat.succ hk).trans
        (congrArg Nat.succ (nat_succ_add k k).symm)⟩

/-- If `p² = 2q²`, then `p = 2k` and `q² = 2k²`. -/
theorem nat_halve (p q : Nat) (h : p * p = q * q + q * q) :
    ∃ k, p = k + k ∧ q * q = k * k + k * k := by
  cases nat_parity p with
  | inl hp =>
    obtain ⟨k, hk⟩ := hp
    have e : q * q + q * q = (k + k) * k + (k + k) * k :=
      h.symm.trans ((congrArg (fun x : Nat => x * x) hk).trans (nat_mul_dbl (k + k) k))
    exact ⟨k, hk, (nat_dbl_inj (q * q) ((k + k) * k) e).trans (nat_dbl_mul k k)⟩
  | inr hp =>
    obtain ⟨k, hk⟩ := hp
    have e : q * q + q * q
        = ((((k + k) + 1) * k + k) + (((k + k) + 1) * k + k)) + 1 :=
      calc q * q + q * q
        _ = p * p := h.symm
        _ = ((k + k) + 1) * ((k + k) + 1) := congrArg (fun x : Nat => x * x) hk
        _ = ((k + k) + 1) * (k + k) + ((k + k) + 1) := rfl
        _ = (((k + k) + 1) * k + ((k + k) + 1) * k) + ((k + k) + 1) :=
              congrArg (fun x : Nat => x + ((k + k) + 1)) (nat_mul_dbl ((k + k) + 1) k)
        _ = ((((k + k) + 1) * k + ((k + k) + 1) * k) + (k + k)) + 1 := rfl
        _ = ((((k + k) + 1) * k + k) + (((k + k) + 1) * k + k)) + 1 :=
              congrArg Nat.succ (nat_shuffle (((k + k) + 1) * k) (((k + k) + 1) * k) k k)
    exact False.elim (nat_dbl_ne_odd (q * q) (((k + k) + 1) * k + k) e)

theorem nat_sq_zero (q : Nat) : q * q + q * q = 0 → q = 0 := by
  cases q with
  | zero => intro _; rfl
  | succ q =>
    intro h
    have h1 : (q + 1) * (q + 1) = 0 := nat_dbl_inj ((q + 1) * (q + 1)) 0 h
    exact False.elim (nat_succ_ne_zero ((q + 1) * q + q) h1)

theorem nat_left_zero (p d : Nat) : p + d = 0 → p = 0 := by
  cases d with
  | zero => intro h; exact h
  | succ d => intro h; exact False.elim (nat_succ_ne_zero (p + d) h)

theorem nat_half_bound (k d N : Nat) : (k + k) + d = N + 1 → ∃ e, k + e = N := by
  cases k with
  | zero => intro _; exact ⟨N, nat_zero_add N⟩
  | succ k =>
    intro h
    have e1 : (k + 1) + Nat.succ (k + d) = (k + 1) + ((k + 1) + d) :=
      congrArg (fun x : Nat => (k + 1) + x) (nat_succ_add k d).symm
    have e2 : (k + 1) + ((k + 1) + d) = N + 1 :=
      (nat_add_assoc (k + 1) (k + 1) d).symm.trans h
    have e3 : Nat.succ ((k + 1) + (k + d)) = Nat.succ N := e1.trans e2
    exact ⟨k + d, nat_succ_inj e3⟩

/-- Infinite descent; `p + d = N` plays the role of `p ≤ N`. -/
theorem nat_descent (N : Nat) :
    ∀ p q d : Nat, p + d = N → p * p = q * q + q * q → q = 0 := by
  induction N with
  | zero =>
    intro p q d hp h
    have p0 : p = 0 := nat_left_zero p d hp
    have hpp : p * p = 0 := congrArg (fun x : Nat => x * x) p0
    exact nat_sq_zero q (h.symm.trans hpp)
  | succ N ih =>
    intro p q d hp h
    obtain ⟨k, hk, h1⟩ := nat_halve p q h
    obtain ⟨j, hj, h2⟩ := nat_halve q k h1
    have hb : (k + k) + d = N + 1 :=
      (congrArg (fun x : Nat => x + d) hk).symm.trans hp
    obtain ⟨e, he⟩ := nat_half_bound k d N hb
    have j0 : j = 0 := ih k j e he h2
    exact hj.trans (congrArg (fun x : Nat => x + x) j0)

theorem nat_one_mul (n : Nat) : 1 * n = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem nat_two_mul (n : Nat) : 2 * n = n + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (congrArg (fun x : Nat => x + 2) ih).trans
      (congrArg Nat.succ (nat_succ_add n n).symm)

theorem nat_sq_eq (n : Nat) : n ^ 2 = n * n :=
  congrArg (fun x : Nat => x * n) (nat_one_mul n)

theorem sqrt_two_irrational :
    ¬ ∃ p q : Nat, q ≠ 0 ∧ p ^ 2 = 2 * q ^ 2 := by
  intro ⟨p, q, hq, h⟩
  have key : p * p = q * q + q * q :=
    (nat_sq_eq p).symm.trans
      (h.trans ((congrArg (fun x : Nat => 2 * x) (nat_sq_eq q)).trans
        (nat_two_mul (q * q))))
  exact hq (nat_descent p p q 0 rfl key)

/-- info: 'sqrt_two_irrational' does not depend on any axioms -/
#guard_msgs in
#print axioms sqrt_two_irrational
