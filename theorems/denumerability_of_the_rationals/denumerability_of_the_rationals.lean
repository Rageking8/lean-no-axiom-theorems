/-
Checked using live.lean-lang.org
Nightly Testing (2026-12-23 without mathlib)

Lean version: 4.39.0-nightly-2026-12-23
Lean git hash: eaca62a86528b9a605694d55f5df39cf05b75bd0
-/

namespace RatDenum

/-! ### `if` lemmas (stated here so the proof depends on no particular core names) -/

theorem dpos {c : Prop} [d : Decidable c] {α : Sort u} {t : c → α} {e : ¬c → α} (h : c) :
    dite c t e = t h :=
  match d with
  | isTrue _   => rfl
  | isFalse hn => absurd h hn

theorem ipos {c : Prop} [d : Decidable c] {α : Sort u} {t e : α} (h : c) : ite c t e = t :=
  match d with
  | isTrue _   => rfl
  | isFalse hn => absurd h hn

theorem ineg {c : Prop} [d : Decidable c] {α : Sort u} {t e : α} (h : ¬c) : ite c t e = e :=
  match d with
  | isTrue hc => absurd hc h
  | isFalse _ => rfl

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

theorem unpair_walk (n : Nat) : ∀ a b, unpair n = (0, b + a) → unpair (n + a) = (a, b)
  | 0,     _, h => h
  | a + 1, b, h =>
    have ih : unpair (n + a) = (a, b + 1) :=
      unpair_walk n a (b + 1) (h.trans (congrArg (Prod.mk 0) (Nat.succ_add b a).symm))
    congrArg step ih

theorem unpair_tri : ∀ s, unpair (tri s) = (0, s)
  | 0     => rfl
  | s + 1 =>
    have h : unpair (tri s + s) = (s, 0) :=
      unpair_walk (tri s) s 0 ((unpair_tri s).trans (congrArg (Prod.mk 0) (Nat.zero_add s).symm))
    congrArg step h

theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) :=
  unpair_walk _ a b (unpair_tri (b + a))

theorem le_tri : ∀ s, s ≤ tri s
  | 0     => Nat.le_refl 0
  | s + 1 => Nat.succ_le_succ (Nat.le_add_left s (tri s))

theorem le_pair (a b : Nat) : b ≤ pair a b :=
  Nat.le_trans (Nat.le_add_right b a) (Nat.le_trans (le_tri (b + a)) (Nat.le_add_right _ a))

/-! ### Integers -/

def flip : Int → Int
  | Int.ofNat n   => Int.negSucc n
  | Int.negSucc n => Int.ofNat (n + 1)

def unz : Nat → Int
  | 0     => Int.ofNat 0
  | n + 1 => flip (unz n)

def dbl : Nat → Nat
  | 0     => 0
  | n + 1 => dbl n + 1 + 1

def z : Int → Nat
  | Int.ofNat n   => dbl n
  | Int.negSucc n => dbl n + 1

theorem unz_dbl : ∀ n, unz (dbl n) = Int.ofNat n
  | 0     => rfl
  | n + 1 => congrArg (fun i => flip (flip i)) (unz_dbl n)

theorem unz_z : ∀ i, unz (z i) = i
  | Int.ofNat n   => unz_dbl n
  | Int.negSucc n => congrArg flip (unz_dbl n)

/-! ### Coding rationals -/

/-- Core's `Nat.succ_ne_zero` uses `propext`. -/
theorem ne0 (n : Nat) : n + 1 ≠ 0 := fun h => Nat.noConfusion h

def mk (i : Int) : Nat → Rat
  | 0     => Rat.mk' 0 1 (ne0 0) rfl
  | b + 1 =>
    if h : Nat.gcd i.natAbs (b + 1) = 1 then Rat.mk' i (b + 1) (ne0 b) h
    else Rat.mk' 0 1 (ne0 0) rfl

theorem mk_self : ∀ q : Rat, mk q.num q.den = q
  | ⟨_, 0,     hd, _⟩ => absurd rfl hd
  | ⟨_, _ + 1, _,  h⟩ => dpos h

def dec (k : Nat) : Rat := mk (unz (unpair k).1) (unpair k).2

def enc (q : Rat) : Nat := pair (z q.num) q.den

theorem dec_enc (q : Rat) : dec (enc q) = q :=
  have h1 : dec (enc q) = mk (unz (z q.num)) q.den :=
    congrArg (fun p : Nat × Nat => mk (unz p.1) p.2) (unpair_pair (z q.num) q.den)
  h1.trans ((congrArg (fun i => mk i q.den) (unz_z q.num)).trans (mk_self q))

/-- Core's `Nat.gcd_one_left` uses `Quot.sound` (through `funext`), so unfold `gcd` by hand:
`gcd 1 n` computes to `if n % 1 = 0 then 1 else _`. -/
theorem gcd_one (n : Nat) : Nat.gcd 1 n = 1 := by
  with_unfolding_all exact dpos (c := n % 1 = 0) (Nat.mod_one n)

/-- `1 / (m + 1)`: these have arbitrarily large codes. -/
def unitFrac (m : Nat) : Rat := Rat.mk' 1 (m + 1) (ne0 m) (gcd_one (m + 1))

theorem le_enc_unitFrac (m : Nat) : m ≤ enc (unitFrac m) :=
  Nat.le_trans (Nat.le_succ m) (le_pair _ (m + 1))

/-! ### Good codes, counting and searching -/

def Good (k : Nat) : Prop := enc (dec k) = k

instance (k : Nat) : Decidable (Good k) := Nat.decEq _ _

theorem good_enc (q : Rat) : Good (enc q) := congrArg enc (dec_enc q)

/-- Number of good codes below `k`. -/
def cnt : Nat → Nat
  | 0     => 0
  | k + 1 => if Good k then cnt k + 1 else cnt k

theorem cnt_good {k : Nat} (h : Good k) : cnt (k + 1) = cnt k + 1 := ipos h
theorem cnt_bad {k : Nat} (h : ¬ Good k) : cnt (k + 1) = cnt k := ineg h

theorem cnt_le_succ (k : Nat) : cnt k ≤ cnt (k + 1) :=
  if h : Good k then Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq (cnt_good h).symm)
  else Nat.le_of_eq (cnt_bad h).symm

theorem cnt_mono {i j : Nat} (h : i ≤ j) : cnt i ≤ cnt j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (cnt_le_succ _)

theorem cnt_lt {i j : Nat} (hi : Good i) (h : i < j) : cnt i < cnt j :=
  Nat.le_trans (Nat.le_of_eq (cnt_good hi).symm) (cnt_mono h)

theorem cnt_inj {i j : Nat} (hi : Good i) (hj : Good j) (h : cnt i = cnt j) : i = j :=
  match Nat.lt_trichotomy i j with
  | .inl hlt        => absurd h (Nat.ne_of_lt (cnt_lt hi hlt))
  | .inr (.inl heq) => heq
  | .inr (.inr hgt) => absurd h.symm (Nat.ne_of_lt (cnt_lt hj hgt))

/-- First good code among `m, m + 1, …`, looking at most `fuel` steps ahead. -/
def search : Nat → Nat → Nat
  | 0,        m => m
  | fuel + 1, m => if Good m then m else search fuel (m + 1)

theorem search_spec : ∀ fuel m j, j ≤ fuel → Good (m + j) →
    Good (search fuel m) ∧ cnt (search fuel m) = cnt m
  | 0,        _, 0,     _,  hg => ⟨hg, rfl⟩
  | 0,        _, j + 1, hj, _  => absurd hj (Nat.not_succ_le_zero j)
  | fuel + 1, m, j,     hj, hg => by
    unfold search
    by_cases hm : Good m
    · rw [ipos hm]; exact ⟨hm, rfl⟩
    · rw [ineg hm]
      cases j with
      | zero => exact absurd hg hm
      | succ j =>
        have hg' : Good (m + 1 + j) := (Nat.succ_add m j).symm ▸ hg
        have ih := search_spec fuel (m + 1) j (Nat.le_of_succ_le_succ hj) hg'
        exact ⟨ih.1, ih.2.trans (cnt_bad hm)⟩

def next (m : Nat) : Nat := search (enc (unitFrac m)) m

theorem next_spec (m : Nat) : Good (next m) ∧ cnt (next m) = cnt m :=
  match Nat.exists_add_eq_of_le (le_enc_unitFrac m) with
  | ⟨j, hj⟩ =>
    search_spec _ m j (Nat.le_trans (Nat.le_add_left j m) (Nat.le_of_eq hj))
      (hj.symm ▸ good_enc (unitFrac m))

/-- The `n`-th good code. -/
def nth : Nat → Nat
  | 0     => next 0
  | n + 1 => next (nth n + 1)

theorem nth_good : ∀ n, Good (nth n)
  | 0     => (next_spec 0).1
  | n + 1 => (next_spec (nth n + 1)).1

theorem cnt_nth : ∀ n, cnt (nth n) = n
  | 0     => (next_spec 0).2
  | n + 1 => (next_spec (nth n + 1)).2.trans
      ((cnt_good (nth_good n)).trans (congrArg (· + 1) (cnt_nth n)))

end RatDenum

open RatDenum in
theorem denumerability_of_the_rationals : ∃ (f : Nat → Rat)
    (g : Rat → Nat), (∀ n, g (f n) = n) ∧ (∀ q, f (g q) = q) := by
  refine ⟨fun n => dec (nth n), fun q => cnt (enc q), fun n => ?_, fun q => ?_⟩
  · exact (congrArg cnt (nth_good n)).trans (cnt_nth n)
  · have h : nth (cnt (enc q)) = enc q :=
      cnt_inj (nth_good _) (good_enc q) (cnt_nth _)
    exact (congrArg dec h).trans (dec_enc q)

/-- info: 'denumerability_of_the_rationals' does not depend on any axioms -/
#guard_msgs in
#print axioms denumerability_of_the_rationals
