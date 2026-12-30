theorem euclids_division_lemma_ver_int (a b : Int) (hb : 0 < b) :
    ∃ q r : Int, (a = b * q + r ∧ 0 ≤ r ∧ r < b) ∧ ∀ q' r' : Int,
      (a = b * q' + r' ∧ 0 ≤ r' ∧ r' < b) → q' = q ∧ r' = r := by
  -- The core versions of these two `Nat` lemmas use `propext`.
  have add_sub : ∀ x n : Nat, x + n - n = x := fun x n =>
    n.rec rfl fun _ ih => (Nat.succ_sub_succ _ _).trans ih
  have cancel : ∀ {n x y : Nat}, n + x = n + y → x = y := fun {n x y} h => by
    rw [← add_sub x n, Nat.add_comm, h, Nat.add_comm, add_sub]
  -- Write `b = j + 1`, so that `r < b` says `r + s = j` for some `s`.
  obtain ⟨j, rfl⟩ : ∃ j : Nat, b = Int.ofNat (j + 1) :=
    match b, hb with | .ofNat (j + 1), _ => ⟨j, rfl⟩
  have lt_of : ∀ {r s}, r + s = j → Int.ofNat r < Int.ofNat (j + 1) := fun {r s} h => by
    have h : r + 1 ≤ j + 1 := Nat.succ_le_succ (h ▸ Nat.le_add_right r s)
    have h : r + 1 - (j + 1) = 0 := h.rec (Nat.sub_self _) fun _ => congrArg Nat.pred
    exact (Int.subNatNat_of_sub_eq_zero h ▸ ⟨_⟩ : Int.NonNeg (Int.subNatNat (j + 1) (r + 1)))
  have of_lt : ∀ {r}, Int.ofNat r < Int.ofNat (j + 1) → ∃ s, r + s = j := fun {r} h => by
    have h : Int.NonNeg (Int.subNatNat (j + 1) (r + 1)) := h
    cases e : r + 1 - (j + 1) with
    | zero => exact Nat.exists_add_eq_of_le (Nat.le_of_succ_le_succ (Nat.le_of_sub_eq_zero e))
    | succ => rw [Int.subNatNat_of_sub_eq_succ e] at h; cases h
  -- Existence and uniqueness in `Nat`.
  have ex : ∀ m : Nat, ∃ t s r, m = (j + 1) * t + s ∧ s + r = j := fun m => by
    induction m with
    | zero => exact ⟨0, 0, j, rfl, Nat.zero_add j⟩
    | succ m ih =>
      match ih with
      | ⟨t, s, 0, e, h⟩ => cases h; exact ⟨t + 1, 0, s, congrArg _ e, Nat.zero_add s⟩
      | ⟨t, s, r + 1, e, h⟩ => exact ⟨t, s + 1, r, congrArg _ e, (Nat.succ_add s r).trans h⟩
  have le : ∀ {t s t' s' r'}, (j + 1) * t + s = (j + 1) * t' + s' → s' + r' = j → t ≤ t' :=
    fun {t s t' s' r'} e h => Nat.le_of_not_lt fun ht => Nat.lt_irrefl ((j + 1) * t' + s') <|
      have h : s' < j + 1 := Nat.lt_succ_of_le (h ▸ Nat.le_add_right s' r')
      calc (j + 1) * t' + s'
        _ < (j + 1) * (t' + 1) := Nat.add_lt_add_left h _
        _ ≤ (j + 1) * t := Nat.mul_le_mul_left _ ht
        _ ≤ (j + 1) * t' + s' := e ▸ Nat.le_add_right ..
  have uniq : ∀ {t s r t' s' r'}, (j + 1) * t + s = (j + 1) * t' + s' → s + r = j →
      s' + r' = j → t' = t ∧ s' = s ∧ r' = r := fun e h h' => by
    cases Nat.le_antisymm (le e h') (le e.symm h)
    cases cancel e
    exact ⟨rfl, rfl, cancel (h'.trans h.symm)⟩
  -- Negative quotients: `b * -(t + 1) + r = -(b * t + s + 1)`.
  have neg : ∀ t {r s}, s + r = j → Int.ofNat (j + 1) * Int.negSucc t + Int.ofNat r =
      Int.negSucc ((j + 1) * t + s) := fun t {r s} h => by
    refine Int.subNatNat_of_sub_eq_succ (?_ : (j + 1) * t + j + 1 - r = _)
    rw [← h, ← Nat.add_assoc, Nat.add_right_comm]
    exact add_sub _ r
  match a with
  | .ofNat m =>
    obtain ⟨t, s, r, rfl, h⟩ := ex m
    refine ⟨.ofNat t, .ofNat s, ⟨rfl, ⟨s⟩, lt_of h⟩, ?_⟩
    intro
    | .ofNat t', .ofNat s', ⟨e, _, h'⟩ =>
      obtain ⟨r', h'⟩ := of_lt h'
      obtain ⟨rfl, rfl, _⟩ := uniq (Int.ofNat.inj e) h h'
      exact ⟨rfl, rfl⟩
    | .negSucc t', .ofNat r', ⟨e, _, h'⟩ =>
      obtain ⟨s', h'⟩ := of_lt h'
      cases e.trans (neg t' ((Nat.add_comm s' r').trans h'))
  | .negSucc m =>
    obtain ⟨t, s, r, rfl, h⟩ := ex m
    have hr := lt_of ((Nat.add_comm r s).trans h)
    refine ⟨.negSucc t, .ofNat r, ⟨(neg t h).symm, ⟨r⟩, hr⟩, ?_⟩
    intro
    | .negSucc t', .ofNat r', ⟨e, _, h'⟩ =>
      obtain ⟨s', h'⟩ := of_lt h'
      have h' := (Nat.add_comm s' r').trans h'
      obtain ⟨rfl, _, rfl⟩ := uniq (Int.negSucc.inj (e.trans (neg t' h'))) h h'
      exact ⟨rfl, rfl⟩

/-- info: 'euclids_division_lemma_ver_int' does not depend on any axioms -/
#guard_msgs in
#print axioms euclids_division_lemma_ver_int
