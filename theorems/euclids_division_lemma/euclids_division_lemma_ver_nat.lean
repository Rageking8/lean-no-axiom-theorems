theorem euclids_division_lemma_ver_nat (a b : Nat) (hb : 0 < b) :
    ∃ q r : Nat, (a = b * q + r ∧ r < b) ∧ ∀ q' r' : Nat,
      (a = b * q' + r' ∧ r' < b) → q' = q ∧ r' = r := by
  -- Existence, by induction on `a`.
  have ex : ∃ q r : Nat, a = b * q + r ∧ r < b := by
    induction a with
    | zero => exact ⟨0, 0, rfl, hb⟩
    | succ n ih =>
      obtain ⟨q, r, h, hr⟩ := ih
      cases Nat.lt_or_ge (r + 1) b with
      | inl hlt => exact ⟨q, r + 1, congrArg Nat.succ h, hlt⟩
      | inr hge =>
        have hrb : r + 1 = b := Nat.le_antisymm hr hge
        refine ⟨q + 1, 0, ?_, hb⟩
        calc n + 1 = b * q + (r + 1) := congrArg Nat.succ h
          _ = b * q + b := congrArg (b * q + ·) hrb
          _ = b * (q + 1) + 0 := rfl
  -- If `b * x + s = b * y + t` with `t < b`, then `x ≤ y`.
  have key : ∀ x y s t : Nat, b * x + s = b * y + t → t < b → x ≤ y := by
    intro x y s t e ht
    refine Nat.le_of_not_lt fun hlt => Nat.lt_irrefl (b * y + t) ?_
    calc b * y + t
        < b * y + b := Nat.add_lt_add_left ht _
      _ = b * (y + 1) := rfl
      _ ≤ b * x := Nat.mul_le_mul_left b hlt
      _ ≤ b * x + s := Nat.le_add_right _ _
      _ = b * y + t := e
  -- Left cancellation (the core lemma `Nat.add_left_cancel` uses `propext`).
  have cancel : ∀ n s t : Nat, n + s = n + t → s = t := by
    intro n s t h
    induction n with
    | zero => exact (Nat.zero_add s).symm.trans (h.trans (Nat.zero_add t))
    | succ n ih =>
      exact ih (Nat.succ.inj ((Nat.succ_add n s).symm.trans (h.trans (Nat.succ_add n t))))
  obtain ⟨q, r, h, hr⟩ := ex
  refine ⟨q, r, ⟨h, hr⟩, ?_⟩
  intro q' r' ⟨h', hr'⟩
  have e : b * q' + r' = b * q + r := h'.symm.trans h
  have hq : q' = q :=
    Nat.le_antisymm (key _ _ _ _ e hr) (key _ _ _ _ e.symm hr')
  subst hq
  exact ⟨rfl, cancel _ _ _ e⟩

/-- info: 'euclids_division_lemma_ver_nat' does not depend on any axioms -/
#guard_msgs in
#print axioms euclids_division_lemma_ver_nat
