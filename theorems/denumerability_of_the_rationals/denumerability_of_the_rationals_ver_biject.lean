namespace RatEnum

/-! ### A surjection `e : Nat → Rat` with explicit right inverse `code` -/

/-- Walk along the diagonals of `Int × Nat`, visiting `-(a + 1)` right after `a`. -/
def step : Int × Nat → Int × Nat
  | (.ofNat a, b) => (.negSucc a, b)
  | (.negSucc 0, b) => (.ofNat (b + 1), 0)
  | (.negSucc (a + 1), b) => (.ofNat a, b + 1)

def walk : Nat → Int × Nat
  | 0 => (0, 0)
  | n + 1 => step (walk n)

/-- The index at which the walk reaches `(s, 0)`. -/
def start : Nat → Nat
  | 0 => 0
  | s + 1 => start s + 2 * (s + 1)

theorem walk_row {s : Nat} (h : walk (start s) = (.ofNat s, 0)) :
    ∀ b a, a + b = s → walk (start s + 2 * b) = (.ofNat a, b)
  | 0, _, rfl => h
  | b + 1, a, hs => congrArg (step ∘ step) (walk_row h b (a + 1) ((Nat.succ_add a b).trans hs))

theorem walk_start : ∀ s, walk (start s) = (.ofNat s, 0)
  | 0 => rfl
  | s + 1 => congrArg (step ∘ step) (walk_row (walk_start s) s 0 (Nat.zero_add s))

/-- The rational `z / (b + 1)` if this is in lowest terms, and `0` otherwise. -/
def mk : Int × Nat → Rat
  | (z, b) =>
    if h : z.natAbs.gcd (b + 1) = 1 then ⟨z, b + 1, Nat.noConfusion, h⟩
    else ⟨0, 1, Nat.noConfusion, rfl⟩

def e (n : Nat) : Rat := mk (walk n)

def code : Rat → Nat
  | ⟨.ofNat a, d, _, _⟩ => start (a + (d - 1)) + 2 * (d - 1)
  | ⟨.negSucc a, d, _, _⟩ => start (a + (d - 1)) + 2 * (d - 1) + 1

theorem e_code : ∀ q, e (code q) = q
  | ⟨_, 0, h, _⟩ => absurd rfl h
  | ⟨.ofNat a, b + 1, _, h⟩ =>
    (congrArg mk (walk_row (walk_start _) b a rfl)).trans (dite_eq_left h)
  | ⟨.negSucc a, b + 1, _, h⟩ =>
    (congrArg (mk ∘ step) (walk_row (walk_start _) b a rfl)).trans (dite_eq_left h)

/-! ### The increasing enumeration of the range of `code` -/

def Good (k : Nat) : Prop := code (e k) = k

instance : DecidablePred Good := fun _ => Nat.decEq _ _

/-- The least good index that is at least `s`, given that `f + s` is good. -/
def find : ∀ f s, Good (f + s) → {m // Good m ∧ s ≤ m ∧ ∀ k, s ≤ k → Good k → m ≤ k}
  | 0, s, h => ⟨s, Nat.zero_add s ▸ h, Nat.le_refl s, fun _ hk _ => hk⟩
  | f + 1, s, h =>
    if hs : Good s then ⟨s, hs, Nat.le_refl s, fun _ hk _ => hk⟩
    else
      let ⟨m, hm, hle, hmin⟩ := find f (s + 1) ((congrArg Good (Nat.succ_add f s)).mp h)
      ⟨m, hm, Nat.le_of_succ_le hle, fun k hk hg =>
        hmin k (Nat.lt_of_le_of_ne hk fun he => hs (he ▸ hg)) hg⟩

/-- Core's `Nat.gcd_one_left` uses `Quot.sound`. -/
theorem gcd_one (n : Nat) : Nat.gcd 1 n = 1 := by
  with_unfolding_all exact ite_eq_left (Nat.mod_one n)

/-- The least good index above `n`. It exists because the code of `1 / (n + 2)` exceeds `n`. -/
def next (n : Nat) : {m // Good m ∧ n < m ∧ ∀ k, n < k → Good k → m ≤ k} :=
  find (start (1 + (n + 1)) + (n + 1)) (n + 1) <| by
    rw [Nat.add_assoc, ← Nat.two_mul]
    exact congrArg code (e_code ⟨1, n + 2, Nat.noConfusion, gcd_one _⟩)

def idx : Nat → {k // Good k}
  | 0 => ⟨0, rfl⟩
  | n + 1 => ⟨next (idx n).1, (next (idx n).1).2.1⟩

theorem idx_lt {m n : Nat} (h : m < n) : (idx m).1 < (idx n).1 := by
  induction h with
  | refl => exact (next _).2.2.1
  | step _ ih => exact Nat.lt_trans ih (next _).2.2.1

theorem idx_bracket : ∀ k, ∃ n, (idx n).1 ≤ k ∧ k < (idx (n + 1)).1
  | 0 => ⟨0, Nat.le_refl 0, (next 0).2.2.1⟩
  | k + 1 =>
    let ⟨n, hle, hlt⟩ := idx_bracket k
    match Nat.eq_or_lt_of_le hlt with
    | .inl h => ⟨n + 1, Nat.le_of_eq h.symm, Nat.lt_of_le_of_lt hlt (next _).2.2.1⟩
    | .inr h => ⟨n, Nat.le_succ_of_le hle, h⟩

end RatEnum

open RatEnum in
theorem denumerability_of_the_rationals_ver_biject : ∃ f : Nat → Rat,
    (∀ m n, f m = f n → m = n) ∧ (∀ q, ∃ n, f n = q) := by
  refine ⟨fun n => e (idx n).1, fun m n h => ?_, fun q => ?_⟩
  · have h : (idx m).1 = (idx n).1 := (idx m).2.symm.trans ((congrArg code h).trans (idx n).2)
    match Nat.lt_trichotomy m n with
    | .inl hlt => exact absurd h (Nat.ne_of_lt (idx_lt hlt))
    | .inr (.inl heq) => exact heq
    | .inr (.inr hgt) => exact absurd h.symm (Nat.ne_of_lt (idx_lt hgt))
  · have ⟨n, hle, hlt⟩ := idx_bracket (code q)
    match Nat.eq_or_lt_of_le hle with
    | .inl h => exact ⟨n, (congrArg e h).trans (e_code q)⟩
    | .inr h =>
      exact absurd ((next _).2.2.2 _ h (congrArg code (e_code q))) (Nat.not_le_of_gt hlt)

/-- info: 'denumerability_of_the_rationals_ver_biject' does not depend on any axioms -/
#guard_msgs in
#print axioms denumerability_of_the_rationals_ver_biject
