theorem euclids_division_lemma_ver_nat (a b : Nat) (hb : 0 < b) :
    ∃ q r : Nat, (a = b * q + r ∧ r < b) ∧ ∀ q' r' : Nat,
      (a = b * q' + r' ∧ r' < b) → q' = q ∧ r' = r := by
  -- Existence, by induction on `a`.
  have ⟨q, r, h, hr⟩ : ∃ q r : Nat, a = b * q + r ∧ r < b := by
    induction a with
    | zero => exact ⟨0, 0, rfl, hb⟩
    | succ n ih =>
      obtain ⟨q, r, h, hr⟩ := ih
      obtain rfl | hlt := Nat.eq_or_lt_of_le hr
      · exact ⟨q + 1, 0, congrArg Nat.succ h, hb⟩
      · exact ⟨q, r + 1, congrArg Nat.succ h, hlt⟩
  -- If `b * x + s = b * y + t` with `t < b`, then `x ≤ y`.
  have key {x y s t : Nat} (e : b * x + s = b * y + t) (ht : t < b) : x ≤ y :=
    Nat.le_of_not_lt fun hlt => Nat.not_le_of_lt (Nat.add_lt_add_left ht (b * y)) <|
      Nat.le_trans (Nat.mul_le_mul_left b hlt) (Nat.le_of_add_eq e)
  -- Left cancellation (the core lemma `Nat.add_left_cancel` uses `propext`).
  have cancel {n s t : Nat} (e : n + s = n + t) : s ≤ t :=
    Nat.le_of_not_lt fun hlt => Nat.ne_of_lt (Nat.add_lt_add_left hlt n) e.symm
  refine ⟨q, r, ⟨h, hr⟩, fun q' r' ⟨h', hr'⟩ => ?_⟩
  have e := h'.symm.trans h
  cases Nat.le_antisymm (key e hr) (key e.symm hr')
  exact ⟨rfl, Nat.le_antisymm (cancel e) (cancel e.symm)⟩

/-- info: 'euclids_division_lemma_ver_nat' does not depend on any axioms -/
#guard_msgs in
#print axioms euclids_division_lemma_ver_nat
