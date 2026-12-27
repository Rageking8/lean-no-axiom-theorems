-- The core versions of the next four `Nat` lemmas depend on `propext`, so we reprove them.

theorem natAddRightCancel {a b : Nat} : ∀ m : Nat, a + m = b + m → a = b
  | 0, h => h
  | m + 1, h => natAddRightCancel m (Nat.succ.inj h)

theorem natAddLeftCancel {a b : Nat} (m : Nat) (h : m + a = m + b) : a = b :=
  natAddRightCancel m (by rw [Nat.add_comm a, h, Nat.add_comm])

theorem natSubAddCancel : ∀ {p q : Nat}, p ≤ q → q - p + p = q
  | 0, _, _ => rfl
  | p + 1, 0, h => (Nat.not_succ_le_zero p h).elim
  | p + 1, q + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub]
    exact congrArg Nat.succ (natSubAddCancel (Nat.le_of_succ_le_succ h))

theorem natSubEqZero : ∀ {p q : Nat}, p ≤ q → p - q = 0
  | 0, q, _ => Nat.zero_sub q
  | p + 1, 0, h => (Nat.not_succ_le_zero p h).elim
  | p + 1, q + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub]
    exact natSubEqZero (Nat.le_of_succ_le_succ h)

/-- `Rep x p q` says that the integer `x` is the difference `p - q` of naturals. -/
def Rep : Int → Nat → Nat → Prop
  | .ofNat n, p, q => p = n + q
  | .negSucc n, p, q => q = n + 1 + p

theorem Rep.shift {x : Int} {p q r s : Nat} (h : Rep x p q) (e : p + s = r + q) :
    Rep x r s := by
  cases x with
  | ofNat n =>
    have h : p = n + q := h
    show r = n + s
    apply natAddRightCancel q
    rw [← e, h, Nat.add_right_comm]
  | negSucc n =>
    have h : q = n + 1 + p := h
    show s = n + 1 + r
    apply natAddLeftCancel p
    rw [e, h, Nat.add_comm p, Nat.add_comm (n + 1) r, ← Nat.add_assoc]

theorem Rep.uniq {x : Int} {p q r s : Nat} (h : Rep x p q) (h' : Rep x r s) :
    p + s = r + q := by
  cases x with
  | ofNat n =>
    have h : p = n + q := h
    have h' : r = n + s := h'
    rw [h, h', Nat.add_right_comm]
  | negSucc n =>
    have h : q = n + 1 + p := h
    have h' : s = n + 1 + r := h'
    rw [h, h', Nat.add_comm p, Nat.add_comm r, Nat.add_right_comm]

theorem Rep.inj {x y : Int} {p q : Nat} (h : Rep x p q) (h' : Rep y p q) : x = y := by
  have absurd' : ∀ m n : Nat, p = m + q → q = n + 1 + p → False := fun m n h h' =>
    Nat.lt_irrefl q (Nat.lt_of_le_of_lt (h ▸ Nat.le_add_left q m : q ≤ p)
      (by rw [h', Nat.add_right_comm]; exact Nat.lt_succ_of_le (Nat.le_add_left p n)))
  cases x with
  | ofNat m => cases y with
    | ofNat n => exact congrArg Int.ofNat (natAddRightCancel _ (Eq.trans (Eq.symm h) h'))
    | negSucc n => exact (absurd' m n h h').elim
  | negSucc m => cases y with
    | ofNat n => exact (absurd' n m h' h).elim
    | negSucc n =>
      exact congrArg Int.negSucc
        (Nat.succ.inj (natAddRightCancel _ (Eq.trans (Eq.symm h) h')))

theorem Rep.sub (p q : Nat) : Rep (Int.subNatNat p q) p q := by
  unfold Int.subNatNat
  cases h : q - p with
  | zero => exact (natSubAddCancel (Nat.le_of_sub_eq_zero h)).symm
  | succ k =>
    show q = k + 1 + p
    have hle : p ≤ q := by
      cases Nat.le_total p q with
      | inl hl => exact hl
      | inr hl => rw [natSubEqZero hl] at h; exact (Nat.not_succ_le_zero k (Nat.le_of_eq h.symm)).elim
    rw [← h, natSubAddCancel hle]

theorem Rep.exists (x : Int) : ∃ p q, Rep x p q := by
  cases x with
  | ofNat n => exact ⟨n, 0, rfl⟩
  | negSucc n => exact ⟨0, n + 1, rfl⟩

theorem Rep.negOfNat (t p : Nat) : Rep (Int.negOfNat t) p (t + p) := by
  cases t with
  | zero =>
    show p = 0 + (0 + p)
    rw [Nat.zero_add, Nat.zero_add]
  | succ t => exact rfl

theorem Rep.addNat {x : Int} {p q : Nat} (h : Rep x p q) (k : Nat) :
    Rep (x + Int.ofNat k) (p + k) q := by
  cases x with
  | ofNat n =>
    have h : p = n + q := h
    show p + k = n + k + q
    rw [h, Nat.add_right_comm]
  | negSucc n =>
    have h : q = n + 1 + p := h
    apply Rep.shift (Rep.sub k (n + 1))
    rw [h, Nat.add_comm (n + 1) p, ← Nat.add_assoc, Nat.add_comm k p]

theorem Rep.mulNat (n : Nat) {x : Int} {p q : Nat} (h : Rep x p q) :
    Rep (Int.ofNat n * x) (n * p) (n * q) := by
  cases x with
  | ofNat m =>
    have h : p = m + q := h
    show n * p = n * m + n * q
    rw [h, Nat.mul_add]
  | negSucc m =>
    have h : q = m + 1 + p := h
    rw [h, Nat.mul_add]
    exact Rep.negOfNat _ _

theorem Rep.mulNeg (n : Nat) {x : Int} {p q : Nat} (h : Rep x p q) :
    Rep (Int.negSucc n * x) ((n + 1) * q) ((n + 1) * p) := by
  cases x with
  | ofNat m =>
    have h : p = m + q := h
    rw [h, Nat.mul_add]
    exact Rep.negOfNat _ _
  | negSucc m =>
    have h : q = m + 1 + p := h
    show (n + 1) * q = (n + 1) * (m + 1) + (n + 1) * p
    rw [h, Nat.mul_add]

/-- Existence of quotient and remainder in `Nat`. -/
theorem natDiv (n : Nat) (hn : 0 < n) (m : Nat) : ∃ q r, m = n * q + r ∧ r < n := by
  induction m with
  | zero => exact ⟨0, 0, rfl, hn⟩
  | succ m ih =>
    obtain ⟨q, r, e, hr⟩ := ih
    cases Nat.lt_or_ge (r + 1) n with
    | inl h => exact ⟨q, r + 1, congrArg Nat.succ e, h⟩
    | inr h =>
      refine ⟨q + 1, 0, ?_, hn⟩
      have h' : r + 1 = n := Nat.le_antisymm hr h
      show m + 1 = n * q + n
      rw [e, Nat.add_assoc, h']

theorem natLt {n A B k k' : Nat} (hk : k < n) (h : A < B) : n * A + k < n * B + k' :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (n * A))
    (Nat.le_trans (Nat.mul_le_mul_left n h) (Nat.le_add_right _ _))

/-- Uniqueness of quotient and remainder in `Nat`. -/
theorem natUniq {n A B k k' : Nat} (hk : k < n) (hk' : k' < n)
    (e : n * A + k = n * B + k') : A = B ∧ k = k' := by
  cases Nat.lt_trichotomy A B with
  | inl h => exact (Nat.ne_of_lt (natLt hk h) e).elim
  | inr h => cases h with
    | inl h => subst h; exact ⟨rfl, natAddLeftCancel _ e⟩
    | inr h => exact (Nat.ne_of_lt (natLt hk' h) e.symm).elim

theorem nonneg_elim {r : Int} (h : 0 ≤ r) : ∃ k : Nat, r = Int.ofNat k := by
  cases r with
  | ofNat k => exact ⟨k, rfl⟩
  | negSucc k => exact nomatch (show Int.NonNeg (Int.negSucc k) from h)

theorem lt_elim {k n : Nat} (h : Int.ofNat k < Int.ofNat n) : k < n := by
  have h : Int.NonNeg (Int.subNatNat n (k + 1)) := h
  have hr := Rep.sub n (k + 1)
  generalize Int.subNatNat n (k + 1) = x at h hr
  cases h with
  | mk m =>
    have hr : n = m + (k + 1) := hr
    rw [hr]; exact Nat.le_add_left _ _

theorem lt_intro {k n : Nat} (h : k < n) : Int.ofNat k < Int.ofNat n := by
  show Int.NonNeg (Int.subNatNat n (k + 1))
  have e : Int.subNatNat n (k + 1) = Int.ofNat (n - (k + 1)) :=
    Rep.inj (Rep.sub _ _) (natSubAddCancel h).symm
  rw [e]; exact ⟨_⟩

/-- The division lemma for `|b| = m + 1`, where `mk u v` stands for `±(u - v)`. -/
theorem euclid_core (a b : Int) (m : Nat) (mk : Nat → Nat → Int)
    (hmul : ∀ u v, Rep (b * mk u v) ((m + 1) * u) ((m + 1) * v))
    (hsurj : ∀ q, ∃ u v, q = mk u v)
    (hmk : ∀ {u v u' v'}, u + v' = u' + v → mk u v = mk u' v') :
    ∃ q r : Int, (a = b * q + r ∧ 0 ≤ r ∧ r < Int.ofNat (m + 1)) ∧
      ∀ q' r' : Int, (a = b * q' + r' ∧ 0 ≤ r' ∧ r' < Int.ofNat (m + 1)) →
      q' = q ∧ r' = r := by
  obtain ⟨p, s, ha⟩ := Rep.exists a
  obtain ⟨u, k, e, hk⟩ := natDiv (m + 1) (Nat.succ_pos m) (p + m * s)
  have hrep : Rep a ((m + 1) * u + k) ((m + 1) * s) := by
    apply ha.shift
    rw [← e, Nat.succ_mul, Nat.add_assoc]
  refine ⟨mk u s, Int.ofNat k,
    ⟨hrep.inj ((hmul u s).addNat k), ⟨k⟩, lt_intro hk⟩, ?_⟩
  intro q' r' ⟨e', h0, hlt⟩
  obtain ⟨k', rfl⟩ := nonneg_elim h0
  obtain ⟨u', v', rfl⟩ := hsurj q'
  have h' := (hmul u' v').addNat k'
  rw [← e'] at h'
  have h := h'.uniq hrep
  rw [Nat.add_right_comm, Nat.add_right_comm _ k, ← Nat.mul_add, ← Nat.mul_add] at h
  obtain ⟨h1, h2⟩ := natUniq (lt_elim hlt) hk h
  exact ⟨hmk h1, congrArg Int.ofNat h2⟩

theorem euclids_division_lemma_ver_gen (a b : Int) (hb : b ≠ 0) :
    ∃ q r : Int, (a = b * q + r ∧ 0 ≤ r ∧ r < b.natAbs) ∧
      ∀ q' r' : Int, (a = b * q' + r' ∧ 0 ≤ r' ∧ r' < b.natAbs) →
      q' = q ∧ r' = r := by
  cases b with
  | ofNat n => cases n with
    | zero => exact (hb rfl).elim
    | succ m =>
      refine euclid_core a _ m Int.subNatNat
        (fun u v => Rep.mulNat (m + 1) (Rep.sub u v)) (fun q => ?_)
        (fun {u v _ _} e => ((Rep.sub u v).shift e).inj (Rep.sub _ _))
      obtain ⟨u, v, h⟩ := Rep.exists q
      exact ⟨u, v, h.inj (Rep.sub u v)⟩
  | negSucc m =>
    refine euclid_core a _ m (fun u v => Int.subNatNat v u)
      (fun u v => Rep.mulNeg m (Rep.sub v u)) (fun q => ?_)
      (fun {u v u' v'} e => ((Rep.sub v u).shift
        (by rw [Nat.add_comm, ← e, Nat.add_comm])).inj (Rep.sub _ _))
    obtain ⟨u, v, h⟩ := Rep.exists q
    exact ⟨v, u, h.inj (Rep.sub u v)⟩

/-- info: 'euclids_division_lemma_ver_gen' does not depend on any axioms -/
#guard_msgs in
#print axioms euclids_division_lemma_ver_gen
