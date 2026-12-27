theorem euclids_division_lemma_ver_int (a b : Int) (hb : 0 < b) :
    ∃ q r : Int, (a = b * q + r ∧ 0 ≤ r ∧ r < b) ∧ ∀ q' r' : Int,
      (a = b * q' + r' ∧ 0 ≤ r' ∧ r' < b) → q' = q ∧ r' = r := by
  -- axiom-free versions of three `Nat` lemmas whose core proofs use `propext`
  have add_cancel : ∀ n x y : Nat, n + x = n + y → x = y := by
    intro n x y h
    induction n with
    | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
    | succ n ih => rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.succ.inj h)
  have add_sub_left : ∀ n m : Nat, n + m - n = m := by
    intro n m
    induction n with
    | zero => exact Nat.zero_add m
    | succ n ih => rw [Nat.succ_add, Nat.succ_sub_succ]; exact ih
  have sub_zero_of_le : ∀ n m : Nat, n ≤ m → n - m = 0 := by
    intro n m h
    induction h with
    | refl => exact Nat.sub_self n
    | step _ ih => exact congrArg Nat.pred ih
  -- `m - n ≥ 0` in `Int` gives `n ≤ m` in `Nat`
  have nonneg_sub : ∀ m n : Nat, Int.NonNeg (Int.subNatNat m n) → n ≤ m := by
    intro m n h
    unfold Int.subNatNat at h
    cases e : n - m with
    | zero => exact Nat.le_of_sub_eq_zero e
    | succ d => rw [e] at h; cases h
  -- and conversely
  have sub_nonneg : ∀ m n : Nat, n ≤ m → Int.NonNeg (Int.subNatNat m n) := by
    intro m n h
    unfold Int.subNatNat
    rw [sub_zero_of_le n m h]
    exact Int.NonNeg.mk _
  -- `s - (s + (m + 1)) = -(m + 1)`
  have sub_neg : ∀ s m : Nat, Int.subNatNat s (s + (m + 1)) = Int.negSucc m := by
    intro s m
    unfold Int.subNatNat
    rw [add_sub_left]
  -- existence of quotient and remainder in `Nat`
  have nat_ex : ∀ k : Nat, 0 < k → ∀ m : Nat, ∃ t s : Nat, m = k * t + s ∧ s < k := by
    intro k hk m
    induction m with
    | zero => exact ⟨0, 0, rfl, hk⟩
    | succ m ih =>
      obtain ⟨t, s, e, hs⟩ := ih
      cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hs) with
      | inl h =>
        refine ⟨t + 1, 0, ?_, hk⟩
        rw [e, Nat.add_assoc]
        exact congrArg (k * t + ·) h
      | inr h => exact ⟨t, s + 1, congrArg Nat.succ e, h⟩
  -- uniqueness of quotient and remainder in `Nat`
  have nat_lt : ∀ k t s t' s' : Nat, s < k → k * t + s = k * t' + s' → ¬ t < t' := by
    intro k t s t' s' hs e h
    have h1 : k * t + k ≤ k * t' := Nat.mul_le_mul_left k h
    have h2 : k * t + s < k * t + k := Nat.add_lt_add_left hs _
    have h3 : k * t + s < k * t + s := by
      conv => rhs; rw [e]
      exact Nat.lt_of_lt_of_le h2 (Nat.le_trans h1 (Nat.le_add_right _ _))
    exact Nat.lt_irrefl _ h3
  have nat_un : ∀ k t s t' s' : Nat, s < k → s' < k → k * t + s = k * t' + s' →
      t = t' ∧ s = s' := by
    intro k t s t' s' hs hs' e
    have ht : t = t' := by
      cases Nat.lt_or_ge t t' with
      | inl h => exact absurd h (nat_lt k t s t' s' hs e)
      | inr h =>
        cases Nat.eq_or_lt_of_le h with
        | inl h => exact h.symm
        | inr h => exact absurd h (nat_lt k t' s' t s hs' e.symm)
    subst ht
    exact ⟨rfl, add_cancel _ _ _ e⟩
  -- for `s < k`, `k * (-(t + 1)) + s` is a negative number `-(m + 1)`
  have neg_form : ∀ k t s : Nat, s < k → ∃ m : Nat, s + (m + 1) = k * (t + 1) ∧
      Int.ofNat k * Int.negSucc t + Int.ofNat s = Int.negSucc m := by
    intro k t s hs
    obtain ⟨d, hd⟩ := Nat.exists_add_eq_of_le (Nat.succ_le_of_lt hs)
    have e : s + ((k * t + d) + 1) = k * (t + 1) := by
      refine Eq.trans ?_ (congrArg (k * t + ·) hd)
      show s + ((k * t + d) + 1) = k * t + (Nat.succ s + d)
      rw [Nat.succ_add]
      exact congrArg Nat.succ (Nat.add_left_comm s (k * t) d)
    refine ⟨k * t + d, e, ?_⟩
    show Int.negOfNat (k * (t + 1)) + Int.ofNat s = _
    rw [← e]
    exact sub_neg s (k * t + d)
  -- main argument
  cases b with
  | negSucc j => cases hb
  | ofNat k =>
    have hk : 0 < k := nonneg_sub k 1 hb
    -- a remainder is a natural number smaller than `k`
    have rem : ∀ r : Int, 0 ≤ r → r < Int.ofNat k → ∃ s : Nat, r = Int.ofNat s ∧ s < k := by
      intro r h0 h1
      cases r with
      | ofNat s => exact ⟨s, rfl, nonneg_sub k (s + 1) h1⟩
      | negSucc s => cases h0
    have nn : ∀ s : Nat, (0 : Int) ≤ Int.ofNat s := fun s => Int.NonNeg.mk _
    have lt : ∀ s : Nat, s < k → Int.ofNat s < Int.ofNat k := fun s h => sub_nonneg k (s + 1) h
    cases a with
    | ofNat m =>
      obtain ⟨t, s, e, hs⟩ := nat_ex k hk m
      refine ⟨Int.ofNat t, Int.ofNat s, ⟨congrArg Int.ofNat e, nn s, lt s hs⟩, ?_⟩
      intro q' r' ⟨h, h0, h1⟩
      obtain ⟨s', rfl, hs'⟩ := rem r' h0 h1
      cases q' with
      | ofNat t' =>
        have h : m = k * t' + s' := Int.ofNat.inj h
        obtain ⟨rfl, rfl⟩ := nat_un k t' s' t s hs' hs (h.symm.trans e)
        exact ⟨rfl, rfl⟩
      | negSucc t' =>
        obtain ⟨n, _, hn⟩ := neg_form k t' s' hs'
        cases h.trans hn
    | negSucc m =>
      obtain ⟨t, s, e, hs⟩ := nat_ex k hk m
      obtain ⟨d, hd⟩ := Nat.exists_add_eq_of_le (Nat.succ_le_of_lt hs)
      have hdk : d < k := by
        rw [← hd, Nat.succ_add]
        exact Nat.succ_le_succ (Nat.le_add_left d s)
      obtain ⟨n, hn, hn'⟩ := neg_form k t d hdk
      have hmn : d + (n + 1) = d + (m + 1) := by
        rw [hn, e]
        show k * t + k = d + (k * t + (s + 1))
        rw [Nat.add_left_comm d, Nat.add_comm d]
        exact congrArg (k * t + ·) hd.symm
      have hmn : n = m := Nat.succ.inj (add_cancel _ _ _ hmn)
      subst hmn
      refine ⟨Int.negSucc t, Int.ofNat d, ⟨hn'.symm, nn d, lt d hdk⟩, ?_⟩
      intro q' r' ⟨h, h0, h1⟩
      obtain ⟨s', rfl, hs'⟩ := rem r' h0 h1
      cases q' with
      | ofNat t' => cases h
      | negSucc t' =>
        obtain ⟨n', hn1, hn2⟩ := neg_form k t' s' hs'
        have : n = n' := Int.negSucc.inj (h.trans hn2)
        subst this
        have e2 : k * (t' + 1) + d = k * (t + 1) + s' := by
          rw [← hn1, ← hn, Nat.add_right_comm s', Nat.add_right_comm d,
            Nat.add_comm s' d]
        obtain ⟨h1, h2⟩ := nat_un k (t' + 1) d (t + 1) s' hdk hs' e2
        exact ⟨congrArg Int.negSucc (Nat.succ.inj h1), congrArg Int.ofNat h2.symm⟩

/-- info: 'euclids_division_lemma_ver_int' does not depend on any axioms -/
#guard_msgs in
#print axioms euclids_division_lemma_ver_int
