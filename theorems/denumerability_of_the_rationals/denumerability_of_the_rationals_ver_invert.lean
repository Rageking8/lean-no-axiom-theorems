namespace RatDenum

/-! ### Pairing -/

def step : Nat × Nat → Nat × Nat
  | (a, 0)     => (0, a + 1)
  | (a, b + 1) => (a + 1, b)

def unpair : Nat → Nat × Nat
  | 0     => (0, 0)
  | n + 1 => step (unpair n)

/-- Triangular numbers. -/
def tri : Nat → Nat
  | 0     => 0
  | s + 1 => tri s + s + 1

def pair (a b : Nat) : Nat := tri (b + a) + a

theorem unpair_walk {n : Nat} : ∀ a b, unpair n = (0, b + a) → unpair (n + a) = (a, b)
  | 0,     _, h => h
  | a + 1, b, h => congrArg step (unpair_walk a (b + 1) (Nat.succ_add b a ▸ h))

theorem unpair_tri : ∀ s, unpair (tri s) = (0, s)
  | 0     => rfl
  | s + 1 => congrArg step (unpair_walk s 0 ((Nat.zero_add s).symm ▸ unpair_tri s))

theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) :=
  unpair_walk a b (unpair_tri (b + a))

/-! ### Coding rationals -/

def encInt : Int → Nat
  | .ofNat n   => pair 0 n
  | .negSucc n => pair 1 n

def decInt (k : Nat) : Int :=
  match unpair k with
  | (0, n)     => .ofNat n
  | (_ + 1, n) => .negSucc n

theorem decInt_encInt (i : Int) : decInt (encInt i) = i := by
  cases i <;> rw [encInt, decInt, unpair_pair]

def mk (d : Nat) (i : Int) : Rat :=
  if h : d ≠ 0 ∧ i.natAbs.Coprime d then ⟨i, d, h.1, h.2⟩ else default

def dec (k : Nat) : Rat := mk (unpair k).1 (decInt (unpair k).2)

def enc (q : Rat) : Nat := pair q.den (encInt q.num)

theorem dec_enc (q : Rat) : dec (enc q) = q := by
  rw [dec, enc, unpair_pair, decInt_encInt]
  exact dite_eq_left ⟨q.den_nz, q.reduced⟩

/-- `1 / (m + 1)`: these have arbitrarily large codes. Core's `Nat.succ_ne_zero` uses `propext` and
`Nat.gcd_one_left` uses `Quot.sound`, so avoid the former and unfold `gcd` by hand for the latter:
`gcd 1 n` computes to `if n % 1 = 0 then 1 else _`. -/
def unitFrac (m : Nat) : Rat :=
  ⟨1, m + 1, (Nat.noConfusion ·), by with_unfolding_all exact ite_eq_left (Nat.mod_one (m + 1))⟩

/-! ### Good codes, counting and searching -/

def Good (k : Nat) : Prop := enc (dec k) = k

instance (k : Nat) : Decidable (Good k) := Nat.decEq _ _

theorem good_enc (q : Rat) : Good (enc q) := congrArg enc (dec_enc q)

/-- Number of good codes below `k`. -/
def cnt : Nat → Nat
  | 0     => 0
  | k + 1 => if Good k then cnt k + 1 else cnt k

theorem cnt_good {k : Nat} (h : Good k) : cnt (k + 1) = cnt k + 1 := ite_eq_left h

theorem cnt_lt {i j : Nat} (hi : Good i) (h : i < j) : cnt i < cnt j := by
  induction h with
  | refl => exact Nat.le_of_eq (cnt_good hi).symm
  | step _ ih => exact iteInduction (fun _ => Nat.lt_succ_of_lt ih) (fun _ => ih)

theorem cnt_inj {i j : Nat} (hi : Good i) (hj : Good j) (h : cnt i = cnt j) : i = j :=
  match Nat.lt_trichotomy i j with
  | .inl hlt        => absurd h (Nat.ne_of_lt (cnt_lt hi hlt))
  | .inr (.inl heq) => heq
  | .inr (.inr hgt) => absurd h.symm (Nat.ne_of_lt (cnt_lt hj hgt))

/-- First good code among `m, m + 1, …, m + fuel`, the last of which is good. -/
def search : ∀ fuel m, Good (fuel + m) → {k // Good k ∧ cnt k = cnt m}
  | 0,        m, h => ⟨m, Nat.zero_add m ▸ h, rfl⟩
  | fuel + 1, m, h =>
    if hm : Good m then ⟨m, hm, rfl⟩
    else
      have ⟨k, hk, e⟩ := search fuel (m + 1) (cast (congrArg Good (Nat.succ_add fuel m)) h)
      ⟨k, hk, e.trans (ite_eq_right hm)⟩

/-- The first good code after `m`. -/
def next (m : Nat) : {k // Good k ∧ cnt k = cnt (m + 1)} :=
  search _ (m + 1) (good_enc (unitFrac m))

/-- The `n`-th good code (`0` is not good). -/
def nth : ∀ n, {k // Good k ∧ cnt k = n}
  | 0     => next 0
  | n + 1 =>
    have ⟨m, hm, e⟩ := nth n
    ⟨next m, (next m).2.1, by rw [(next m).2.2, cnt_good hm, e]⟩

end RatDenum

open RatDenum in
theorem denumerability_of_the_rationals_ver_invert : ∃ (f : Nat → Rat)
    (g : Rat → Nat), (∀ n, g (f n) = n) ∧ (∀ q, f (g q) = q) := by
  refine ⟨fun n => dec (nth n), fun q => cnt (enc q), fun n => ?_, fun q => ?_⟩
  · exact (congrArg cnt (nth n).2.1).trans (nth n).2.2
  · exact (congrArg dec (cnt_inj (nth _).2.1 (good_enc q) (nth _).2.2)).trans (dec_enc q)

/-- info: 'denumerability_of_the_rationals_ver_invert' does not depend on any axioms -/
#guard_msgs in
#print axioms denumerability_of_the_rationals_ver_invert
