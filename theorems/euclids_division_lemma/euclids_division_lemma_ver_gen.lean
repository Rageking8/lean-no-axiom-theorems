-- `Int.subNatNat p q` is the integer `p - q`. Its core lemmas depend on `propext`, so the ones
-- needed are reproved here.

theorem sub_succ (p q : Nat) : Int.subNatNat (p + 1) (q + 1) = Int.subNatNat p q := by
  rw [Int.subNatNat, Nat.succ_sub_succ, Nat.succ_sub_succ, Int.subNatNat]

theorem sub_shift (p q : Nat) : ∀ k, Int.subNatNat (p + k) (q + k) = Int.subNatNat p q
  | 0 => rfl
  | k + 1 => (sub_succ _ _).trans (sub_shift p q k)

theorem sub_zero (n : Nat) : Int.subNatNat n 0 = Int.ofNat n := by
  rw [Int.subNatNat, Nat.zero_sub]; rfl

theorem sub_surj : ∀ x : Int, ∃ p q, x = Int.subNatNat p q
  | .ofNat n => ⟨n, 0, (sub_zero n).symm⟩
  | .negSucc n => ⟨0, n + 1, rfl⟩

theorem sub_add (k : Nat) : ∀ p q,
    Int.subNatNat p q + Int.ofNat k = Int.subNatNat (p + k) q
  | p, 0 => by rw [sub_zero, sub_zero]; rfl
  | 0, q + 1 => by rw [Nat.zero_add]; rfl
  | p + 1, q + 1 => by rw [sub_succ, sub_add k p q, Nat.succ_add, sub_succ]

theorem mul_sub (n : Nat) : ∀ p q,
    Int.ofNat n * Int.subNatNat p q = Int.subNatNat (n * p) (n * q)
  | p, 0 => by rw [sub_zero]; exact (sub_zero _).symm
  | 0, q + 1 => Int.negOfNat_eq_subNatNat_zero _
  | p + 1, q + 1 => by rw [sub_succ, mul_sub n p q]; exact (sub_shift _ _ n).symm

theorem sub_congr {p q r s : Nat} (h : p + s = r + q) :
    Int.subNatNat p q = Int.subNatNat r s := by
  rw [← sub_shift p q s, h, Nat.add_comm q, sub_shift]

theorem sub_inj {p q r s : Nat} (h : Int.subNatNat p q = Int.subNatNat r s) :
    p + s = r + q := by
  have key : ∀ p q s, Int.subNatNat p q + Int.ofNat (s + q) = Int.ofNat (p + s) := by
    intro p q s
    rw [sub_add, ← Nat.add_assoc, ← sub_zero]
    exact sub_congr rfl
  exact Int.ofNat.inj (by rw [← key p q s, h, Nat.add_comm s, key])

theorem ofNat_lt {k n : Nat} : Int.ofNat k < Int.ofNat n ↔ k < n := by
  constructor <;> intro h
  · obtain ⟨d, e⟩ := Int.NonNeg.elim h
    have h : n = d + (k + 1) := sub_inj (e.trans (sub_zero d).symm)
    exact h ▸ Nat.le_add_left _ _
  · obtain ⟨d, rfl⟩ := Nat.exists_add_eq_of_le h
    exact Int.nonneg_def.2
      ⟨d, (sub_congr (s := 0) (Nat.add_comm _ d)).trans (sub_zero d)⟩

/-- Existence of quotient and remainder in `Nat`. -/
theorem natDiv {n : Nat} (hn : 0 < n) : ∀ m, ∃ q r, m = n * q + r ∧ r < n
  | 0 => ⟨0, 0, rfl, hn⟩
  | m + 1 => by
    obtain ⟨q, r, rfl, hr⟩ := natDiv hn m
    cases Nat.eq_or_lt_of_le hr with
    | inl h => exact ⟨q + 1, 0, congrArg (n * q + ·) h, hn⟩
    | inr h => exact ⟨q, r + 1, rfl, h⟩

theorem natLe {n A B k k' : Nat} (hk' : k' < n) (e : n * A + k = n * B + k') : A ≤ B :=
  Nat.le_of_not_lt fun h => Nat.not_le_of_lt (Nat.add_lt_add_left hk' _)
    (e ▸ Nat.le_trans (Nat.mul_le_mul_left n h) (Nat.le_add_right _ _))

theorem natAddRightCancel {a b : Nat} : ∀ m, a + m = b + m → a = b
  | 0, h => h
  | m + 1, h => natAddRightCancel m (Nat.succ.inj h)

/-- Uniqueness of quotient and remainder in `Nat`. -/
theorem natUniq {n A B k k' : Nat} (hk : k < n) (hk' : k' < n)
    (e : n * A + k = n * B + k') : A = B ∧ k = k' := by
  cases Nat.le_antisymm (natLe hk' e) (natLe hk e.symm)
  exact ⟨rfl, natAddRightCancel (n * A) (by rw [Nat.add_comm, e, Nat.add_comm])⟩

/-- The division lemma for `b = m + 1`. -/
theorem euclid_pos (a : Int) (m : Nat) :
    ∃ q r : Int, (a = Int.ofNat (m + 1) * q + r ∧ 0 ≤ r ∧ r < Int.ofNat (m + 1)) ∧
      ∀ q' r' : Int, (a = Int.ofNat (m + 1) * q' + r' ∧ 0 ≤ r' ∧ r' < Int.ofNat (m + 1)) →
      q' = q ∧ r' = r := by
  obtain ⟨p, s, rfl⟩ := sub_surj a
  obtain ⟨u, k, e, hk⟩ := natDiv (Nat.succ_pos m) (p + m * s)
  have ha : Int.subNatNat p s = Int.ofNat (m + 1) * Int.subNatNat u s + Int.ofNat k := by
    rw [mul_sub, sub_add]
    exact sub_congr (by rw [← e, Nat.succ_mul, Nat.add_assoc])
  refine ⟨_, _, ⟨ha, ⟨k⟩, ofNat_lt.2 hk⟩, fun q' r' ⟨e', h0, hlt⟩ => ?_⟩
  cases r' with
  | negSucc => cases h0
  | ofNat k' =>
    obtain ⟨u', v', rfl⟩ := sub_surj q'
    rw [ha, mul_sub, mul_sub, sub_add, sub_add] at e'
    have h := sub_inj e'
    rw [Nat.add_right_comm, Nat.add_right_comm _ k', ← Nat.mul_add, ← Nat.mul_add] at h
    obtain ⟨h1, h2⟩ := natUniq hk (ofNat_lt.1 hlt) h
    exact ⟨sub_congr h1.symm, congrArg Int.ofNat h2.symm⟩

theorem negSucc_mul_neg (m : Nat) : ∀ q : Int, Int.negSucc m * -q = Int.ofNat (m + 1) * q
  | 0 | .ofNat (_ + 1) | .negSucc _ => rfl

theorem euclids_division_lemma_ver_gen (a b : Int) (hb : b ≠ 0) :
    ∃ q r : Int, (a = b * q + r ∧ 0 ≤ r ∧ r < b.natAbs) ∧
      ∀ q' r' : Int, (a = b * q' + r' ∧ 0 ≤ r' ∧ r' < b.natAbs) →
      q' = q ∧ r' = r := by
  match b with
  | 0 => exact (hb rfl).elim
  | .ofNat (m + 1) => exact euclid_pos a m
  | .negSucc m =>
    obtain ⟨q, r, ⟨e, h⟩, uniq⟩ := euclid_pos a m
    refine ⟨-q, r, ⟨by rw [negSucc_mul_neg]; exact e, h⟩, fun q' r' ⟨e', h'⟩ => ?_⟩
    rw [← Int.neg_neg q', negSucc_mul_neg] at e'
    obtain ⟨h1, h2⟩ := uniq _ _ ⟨e', h'⟩
    exact ⟨Int.eq_neg_of_eq_neg h1.symm, h2⟩

/-- info: 'euclids_division_lemma_ver_gen' does not depend on any axioms -/
#guard_msgs in
#print axioms euclids_division_lemma_ver_gen
