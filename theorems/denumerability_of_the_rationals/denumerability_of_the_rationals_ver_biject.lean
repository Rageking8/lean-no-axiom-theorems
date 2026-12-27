namespace RatEnum

/-! ### Walking along the diagonals of `Nat × Nat` -/

def step : Nat × Nat → Nat × Nat
  | (0, b) => (b + 1, 0)
  | (a + 1, b) => (a, b + 1)

def walk : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => step (walk n)

def start : Nat → Nat
  | 0 => 0
  | s + 1 => start s + s + 1

theorem walk_row (s : Nat) (h : walk (start s) = (s, 0)) :
    ∀ b a, a + b = s → walk (start s + b) = (a, b)
  | 0, a, e => by
    cases e
    exact h
  | b + 1, a, e => by
    have ih := walk_row s h b (a + 1) ((Nat.succ_add a b).trans e)
    show step (walk (start s + b)) = _
    rw [ih]
    rfl

theorem walk_start : ∀ s, walk (start s) = (s, 0)
  | 0 => rfl
  | s + 1 => by
    show step (walk (start s + s)) = _
    rw [walk_row s (walk_start s) s 0 (Nat.zero_add s)]
    rfl

def pair (a b : Nat) : Nat := start (a + b) + b

theorem walk_pair (a b : Nat) : walk (pair a b) = (a, b) :=
  walk_row _ (walk_start _) b a rfl

/-! ### A surjection `e : Nat → Rat` with explicit right inverse `code` -/

/-- Two steps of the fuel-based recursion behind `Nat.gcd`, by definitional unfolding.
(The library's unfolding lemma goes through `funext`, hence `Quot.sound`.) -/
theorem fix_aux (h : (_ : Nat) ×' Nat → Nat)
    (F : (x : (_ : Nat) ×' Nat) →
      ((y : (_ : Nat) ×' Nat) → InvImage (· < ·) h y x → Nat) → Nat)
    (d : Nat) (h₁ : h ⟨1, d⟩ = 1)
    (F₁ : ∀ R : (_ : Nat) ×' Nat → Nat, F ⟨1, d⟩ (fun y _ => R y) = R ⟨d % 1, 1⟩)
    (F₀ : ∀ R : (_ : Nat) ×' Nat → Nat, F ⟨0, 1⟩ (fun y _ => R y) = 1) :
    WellFounded.Nat.fix h F ⟨1, d⟩ = 1 := by
  unfold WellFounded.Nat.fix
  rw [h₁]
  refine (F₁ _).trans ?_
  rw [Nat.mod_one]
  exact F₀ _

theorem gcd_one (d : Nat) : Nat.gcd 1 d = 1 := by
  delta Nat.gcd Nat.gcd._unary
  exact fix_aux _ _ d rfl (fun _ => rfl) (fun _ => rfl)

/-- The rational `1 / (d + 1)`. -/
def unit (d : Nat) : Rat := ⟨1, d + 1, fun h => Nat.noConfusion h, gcd_one (d + 1)⟩

def mk (z : Int) (d : Nat) : Rat :=
  if h : d ≠ 0 ∧ Nat.gcd z.natAbs d = 1 then ⟨z, d, h.1, h.2⟩ else unit 0

theorem mk_self (q : Rat) : mk q.num q.den = q :=
  dite_eq_left (⟨q.den_nz, q.reduced⟩ : q.den ≠ 0 ∧ Nat.gcd q.num.natAbs q.den = 1)

def toInt : Nat → Nat → Int
  | 0, a => .ofNat a
  | _ + 1, a => .negSucc a

def dec (p : Nat × Nat) : Rat := mk (toInt (walk p.2).1 p.1) (walk p.2).2

def e (n : Nat) : Rat := dec (walk n)

def codeInt : Int → Nat → Nat
  | .ofNat a, d => pair a (pair 0 d)
  | .negSucc a, d => pair a (pair 1 d)

theorem e_codeInt (z : Int) (d : Nat) : e (codeInt z d) = mk z d := by
  cases z with
  | ofNat a =>
    show dec (walk (pair a (pair 0 d))) = _
    rw [walk_pair]
    show mk (toInt (walk (pair 0 d)).1 a) (walk (pair 0 d)).2 = _
    rw [walk_pair]
    rfl
  | negSucc a =>
    show dec (walk (pair a (pair 1 d))) = _
    rw [walk_pair]
    show mk (toInt (walk (pair 1 d)).1 a) (walk (pair 1 d)).2 = _
    rw [walk_pair]
    rfl

def code (q : Rat) : Nat := codeInt q.num q.den

theorem e_code (q : Rat) : e (code q) = q := (e_codeInt _ _).trans (mk_self q)

/-! ### Bounded least-element search -/

def find (p : Nat → Prop) [DecidablePred p] : Nat → Nat → Nat
  | 0, s => s
  | f + 1, s => if p s then s else find p f (s + 1)

/-- If `p` holds at `s + f`, then `find p f s` is the least `k ≥ s` with `p k`. -/
theorem find_spec (p : Nat → Prop) [DecidablePred p] :
    ∀ f s, p (s + f) →
      p (find p f s) ∧ s ≤ find p f s ∧ ∀ k, s ≤ k → p k → find p f s ≤ k
  | 0, s, h => ⟨h, Nat.le_refl s, fun _ hk _ => hk⟩
  | f + 1, s, h => by
    by_cases hs : p s
    · have he : find p (f + 1) s = s := ite_eq_left hs
      rw [he]
      exact ⟨hs, Nat.le_refl s, fun _ hk _ => hk⟩
    · have he : find p (f + 1) s = find p f (s + 1) := ite_eq_right hs
      rw [he]
      have h' : p (s + 1 + f) := (Nat.succ_add s f).symm ▸ h
      have ih := find_spec p f (s + 1) h'
      refine ⟨ih.1, Nat.le_of_succ_le ih.2.1, fun k hk hpk => ?_⟩
      cases Nat.eq_or_lt_of_le hk with
      | inl heq => exact absurd (heq ▸ hpk) hs
      | inr hlt => exact ih.2.2 k hlt hpk

/-! ### Indices at which `e` takes a new value -/

/-- `e k` differs from all of `e 0, …, e (n - 1)`. -/
def Fresh (q : Rat) : Nat → Prop
  | 0 => True
  | n + 1 => e n ≠ q ∧ Fresh q n

instance decEqRat (p q : Rat) : Decidable (p = q) :=
  match p, q with
  | ⟨a, b, _, _⟩, ⟨c, d, _, _⟩ =>
    match Int.decEq a c, Nat.decEq b d with
    | .isTrue h₁, .isTrue h₂ => .isTrue (by cases h₁; cases h₂; rfl)
    | .isFalse h, _ => .isFalse fun h' => h (congrArg Rat.num h')
    | _, .isFalse h => .isFalse fun h' => h (congrArg Rat.den h')

instance decFresh (q : Rat) : ∀ n, Decidable (Fresh q n)
  | 0 => .isTrue trivial
  | n + 1 =>
    match decEqRat (e n) q, decFresh q n with
    | .isTrue h, _ => .isFalse fun h' => h'.1 h
    | .isFalse h, .isTrue h₂ => .isTrue ⟨h, h₂⟩
    | .isFalse _, .isFalse h₂ => .isFalse fun h' => h₂ h'.2

theorem fresh_ne {q : Rat} : ∀ {n i}, Fresh q n → i < n → e i ≠ q
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, hf, h => by
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl heq => exact heq ▸ hf.1
    | inr hlt => exact fresh_ne hf.2 hlt

theorem fresh_of {q : Rat} : ∀ {n}, (∀ i, i < n → e i ≠ q) → Fresh q n
  | 0, _ => trivial
  | n + 1, h =>
    ⟨h n (Nat.lt_succ_self n), fresh_of fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

def New (k : Nat) : Prop := Fresh (e k) k

instance : DecidablePred New := fun k => decFresh (e k) k

/-- The first index at which `q` occurs. -/
def first (q : Rat) : Nat := find (fun k => e k = q) (code q) 0

theorem first_spec (q : Rat) :
    e (first q) = q ∧ ∀ k, e k = q → first q ≤ k :=
  have h := find_spec (fun k => e k = q) (code q) 0
    (show e (0 + code q) = q from (Nat.zero_add (code q)).symm ▸ e_code q)
  ⟨h.1, fun k hk => h.2.2 k (Nat.zero_le k) hk⟩

theorem first_new (q : Rat) : New (first q) := by
  have h := first_spec q
  refine fresh_of fun i hi he => ?_
  exact absurd (h.2 i (he.trans h.1)) (Nat.not_le_of_gt hi)

/-- A strict upper bound for the denominators of `e 0, …, e (n - 1)`. -/
def bound : Nat → Nat
  | 0 => 0
  | n + 1 => bound n + (e n).den

theorem den_le_bound : ∀ {n i}, i < n → (e i).den ≤ bound n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl heq => exact heq ▸ Nat.le_add_left _ _
    | inr hlt => exact Nat.le_trans (den_le_bound hlt) (Nat.le_add_right _ _)

/-- An explicit new index that is at least `n`. -/
def big (n : Nat) : Nat := first (unit (bound n))

theorem le_big (n : Nat) : n ≤ big n := by
  cases Nat.lt_or_ge (big n) n with
  | inr h => exact h
  | inl h =>
    have h₁ := den_le_bound h
    have h₂ : e (big n) = unit (bound n) := (first_spec _).1
    rw [h₂] at h₁
    exact absurd h₁ (Nat.not_succ_le_self _)

/-- The least new index that is at least `n`. -/
def next (n : Nat) : Nat := find New (big n - n) n

theorem add_sub : ∀ {n m : Nat}, n ≤ m → n + (m - n) = m
  | 0, m, _ => Nat.zero_add m
  | n + 1, 0, h => absurd h (Nat.not_succ_le_zero n)
  | n + 1, m + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_add, add_sub (Nat.le_of_succ_le_succ h)]

theorem next_spec (n : Nat) :
    New (next n) ∧ n ≤ next n ∧ ∀ k, n ≤ k → New k → next n ≤ k :=
  find_spec New (big n - n) n
    ((add_sub (le_big n)).symm ▸ first_new (unit (bound n)))

/-- The increasing enumeration of all new indices. -/
def idx : Nat → Nat
  | 0 => next 0
  | n + 1 => next (idx n + 1)

theorem idx_new : ∀ n, New (idx n)
  | 0 => (next_spec 0).1
  | n + 1 => (next_spec (idx n + 1)).1

theorem idx_lt_succ (n : Nat) : idx n < idx (n + 1) := (next_spec (idx n + 1)).2.1

theorem idx_lt {m : Nat} : ∀ {n}, m < n → idx m < idx n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl heq => exact heq ▸ idx_lt_succ m
    | inr hlt => exact Nat.lt_trans (idx_lt hlt) (idx_lt_succ n)

theorem le_idx : ∀ n, n ≤ idx n
  | 0 => Nat.zero_le _
  | n + 1 => Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (le_idx n) (idx_lt_succ n))

theorem idx_surj_aux {k : Nat} (hk : New k) : ∀ n, (∃ m, idx m = k) ∨ idx n ≤ k
  | 0 => .inr ((next_spec 0).2.2 k (Nat.zero_le k) hk)
  | n + 1 => by
    cases idx_surj_aux hk n with
    | inl h => exact .inl h
    | inr h =>
      cases Nat.eq_or_lt_of_le h with
      | inl heq => exact .inl ⟨n, heq⟩
      | inr hlt => exact .inr ((next_spec (idx n + 1)).2.2 k hlt hk)

theorem idx_surj {k : Nat} (hk : New k) : ∃ m, idx m = k := by
  cases idx_surj_aux hk (k + 1) with
  | inl h => exact h
  | inr h => exact absurd (Nat.le_trans (le_idx (k + 1)) h) (Nat.not_succ_le_self k)

theorem ne_of_lt {m n : Nat} (h : m < n) : e (idx m) ≠ e (idx n) :=
  fresh_ne (idx_new n) (idx_lt h)

end RatEnum

open RatEnum in
theorem denumerability_of_the_rationals_ver_biject : ∃ f : Nat → Rat,
    (∀ m n, f m = f n → m = n) ∧ (∀ q, ∃ n, f n = q) := by
  refine ⟨fun n => e (idx n), fun m n h => ?_, fun q => ?_⟩
  · cases Nat.lt_or_ge m n with
    | inl hlt => exact absurd h (ne_of_lt hlt)
    | inr hge =>
      cases Nat.eq_or_lt_of_le hge with
      | inl heq => exact heq.symm
      | inr hlt => exact absurd h.symm (ne_of_lt hlt)
  · cases idx_surj (first_new q) with
    | intro n hn => exact ⟨n, (congrArg e hn).trans (first_spec q).1⟩

/-- info: 'denumerability_of_the_rationals_ver_biject' does not depend on any axioms -/
#guard_msgs in
#print axioms denumerability_of_the_rationals_ver_biject
