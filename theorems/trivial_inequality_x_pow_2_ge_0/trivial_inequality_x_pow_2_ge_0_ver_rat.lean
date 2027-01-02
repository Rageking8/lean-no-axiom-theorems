def RatPow (q : Rat) (n : Nat) : Rat :=
  if h : _ ∧ _ then ⟨q.num ^ n, q.den ^ n, h.1, h.2⟩ else q

namespace AxFree

/-! ### Basic arithmetic, re-proved without `propext` -/

theorem mulAssoc (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 =>
    (congrArg (· + a * b) (mulAssoc a b c)).trans (Nat.left_distrib a (b * c) b).symm

theorem addCancel : ∀ (a : Nat) {b c : Nat}, b + a = c + a → b = c
  | 0, _, _, h => h
  | a + 1, _, _, h => addCancel a (Nat.succ.inj h)

theorem subAdd : ∀ (x y : Nat), y ≤ x → x = x - y + y
  | _, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | x + 1, y + 1, h => by
    rw [Nat.succ_sub_succ]
    exact congrArg Nat.succ (subAdd x y (Nat.le_of_succ_le_succ h))

theorem dvdMulRight {d a : Nat} (h : d ∣ a) (b : Nat) : d ∣ a * b :=
  h.elim fun c hc => ⟨c * b, by rw [hc, mulAssoc]⟩

theorem dvdAdd {d a b : Nat} : d ∣ a → d ∣ b → d ∣ a + b
  | ⟨u, hu⟩, ⟨v, hv⟩ => ⟨u + v, by rw [hu, hv, Nat.left_distrib]⟩

theorem dvdSub {d : Nat} : ∀ {b : Nat} (u v : Nat), b + d * v = d * u → d ∣ b
  | _, u, 0, h => ⟨u, h⟩
  | b, u + 1, v + 1, h => dvdSub u v (addCancel d ((Nat.add_assoc b (d * v) d).trans h))
  | 0, 0, _ + 1, _ => ⟨0, rfl⟩
  | b + 1, 0, v + 1, h => Nat.noConfusion ((Nat.succ_add b (d * (v + 1))).symm.trans h)

theorem dvdOne : ∀ {d : Nat}, d ∣ 1 → d = 1
  | 0, ⟨c, hc⟩ => Nat.noConfusion (hc.trans (Nat.zero_mul c))
  | 1, _ => rfl
  | _ + 2, ⟨0, hc⟩ => Nat.noConfusion hc
  | _ + 2, ⟨_ + 1, hc⟩ => Nat.noConfusion (Nat.succ.inj hc)

/-! ### Euclidean division -/

theorem modGo (y : Nat) (hy : 0 < y) : ∀ (fuel x : Nat) (h : x < fuel),
    ∃ q, x = Nat.modCore.go y hy fuel x h + y * q
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, x, h => by
    show ∃ q, x = (dite (y ≤ x) (fun _ => Nat.modCore.go y hy fuel (x - y) _) (fun _ => x)) + y * q
    cases Nat.decLe y x with
    | isTrue hle =>
      rw [dite_eq_left hle]
      refine (modGo y hy fuel (x - y) (Nat.div_rec_fuel_lemma hy hle h)).elim fun q hq => ⟨q + 1, ?_⟩
      show x = _ + (y * q + y)
      rw [← Nat.add_assoc, ← hq]
      exact subAdd x y hle
    | isFalse hle => rw [dite_eq_right hle]; exact ⟨0, rfl⟩

theorem modSpec (x y : Nat) (hy : 0 < y) : ∃ q, x = x % y + y * q := by
  cases x with
  | zero => exact ⟨0, rfl⟩
  | succ x =>
    show ∃ q, x + 1 = (if y ≤ x + 1 then Nat.modCore (x + 1) y else x + 1) + y * q
    cases Nat.decLe y (x + 1) with
    | isTrue hle =>
      rw [ite_eq_left hle]
      delta Nat.modCore
      rw [dite_eq_left hy]
      exact modGo y hy _ _ _
    | isFalse hle => rw [ite_eq_right hle]; exact ⟨0, rfl⟩

/-! ### `Nat.gcd` is a (scaled) greatest common divisor, proved without `funext` -/

abbrev Spec (m n g : Nat) : Prop :=
  g ∣ m ∧ g ∣ n ∧ ∀ c d, d ∣ c * m → d ∣ c * n → d ∣ c * g

theorem specZero (n : Nat) : Spec 0 n n :=
  ⟨⟨0, rfl⟩, ⟨1, (Nat.mul_one n).symm⟩, fun _ _ _ h => h⟩

theorem specStep {m n g : Nat} (h : Spec (n % (m + 1)) (m + 1) g) : Spec (m + 1) n g :=
  (modSpec n (m + 1) (Nat.succ_pos m)).elim fun q hq =>
    ⟨h.2.1, by rw [hq]; exact dvdAdd h.1 (dvdMulRight h.2.1 q),
      fun c d ⟨v, hv⟩ ⟨u, hu⟩ => h.2.2 c d (dvdSub u (v * q) (by
        rw [← mulAssoc d v q, ← hv, mulAssoc c (m + 1) q, ← Nat.left_distrib, ← hq]
        exact hu)) ⟨v, hv⟩⟩

/-- One step of the functional defining `Nat.gcd`. -/
abbrev F (x : (_ : Nat) ×' Nat)
    (a : (y : (_ : Nat) ×' Nat) → InvImage (· < ·) (fun x : (_ : Nat) ×' Nat => x.1) y x → Nat) :
    Nat :=
  if h : x.1 = 0 then x.2 else
    a ⟨x.2 % x.1, x.1⟩ (Nat.mod_lt _ (Nat.pos_of_ne_zero h))

theorem goSpec : ∀ (k m n : Nat) (h : m < k),
    Spec m n (WellFounded.Nat.fix.go (motive := fun _ => Nat)
      (fun x : (_ : Nat) ×' Nat => x.1) F k ⟨m, n⟩ h)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, n, _ => specZero n
  | k + 1, m + 1, n, _ => specStep (goSpec k (n % (m + 1)) (m + 1) _)

theorem recSpec : ∀ (k m n : Nat),
    Spec m n (Nat.rec (motive := fun _ => (_ : Nat) ×' Nat → Nat)
      (fun x => WellFounded.Nat.fix.go (motive := fun _ => Nat)
        (fun x : (_ : Nat) ×' Nat => x.1) F (x.1 + 1) x (Nat.lt_succ_self _))
      (fun _ ih x => F x fun y _ => ih y) k ⟨m, n⟩)
  | 0, m, n => goSpec (m + 1) m n _
  | _ + 1, 0, n => specZero n
  | k + 1, m + 1, n => specStep (recSpec k (n % (m + 1)) (m + 1))

theorem gcdSpec (m n : Nat) : Spec m n (Nat.gcd m n) := by
  delta Nat.gcd Nat.gcd._unary WellFounded.Nat.fix
  exact recSpec (WellFounded.Nat.eager (m + 1)) m n

/-! ### Squares of coprime numbers are coprime -/

theorem eqOneOfDvdSq {a b d : Nat} (h : Nat.gcd a b = 1) (ha : d ∣ a * a) (hb : d ∣ b * b) :
    d = 1 := by
  have t : ∀ c, d ∣ c * a → d ∣ c * b → d ∣ c := fun c p q => by
    have r := (gcdSpec a b).2.2 c d p q
    rw [h, Nat.mul_one] at r
    exact r
  -- `d` divides `a * b * a` and `a * b * b`, hence `a * b`, hence `a` and `b`, hence `1`.
  have hab : d ∣ a * b := t (a * b)
    (by rw [Nat.mul_comm a b, mulAssoc b a a, Nat.mul_comm b (a * a)]; exact dvdMulRight ha b)
    (by rw [mulAssoc a b b, Nat.mul_comm a (b * b)]; exact dvdMulRight hb a)
  exact dvdOne (t 1 (by rw [Nat.one_mul]; exact t a ha hab)
    (by rw [Nat.one_mul]; exact t b (by rw [Nat.mul_comm b a]; exact hab) hb))

theorem coprimeSq {a b : Nat} (h : Nat.gcd a b = 1) : Nat.gcd (a ^ 2) (b ^ 2) = 1 := by
  have e : ∀ c : Nat, c ^ 2 = c * c := fun c => congrArg (· * c) (Nat.one_mul c)
  rw [e, e]
  exact eqOneOfDvdSq h (gcdSpec _ _).1 (gcdSpec _ _).2.1

/-! ### Nonnegativity -/

theorem intSq : ∀ z : Int, z ^ 2 = Int.ofNat (z.natAbs ^ 2)
  | .ofNat _ => rfl
  | .negSucc _ => rfl

theorem posSucc (k : Nat) : (0 : Int) < Int.ofNat (k + 1) := by
  show Int.NonNeg (Int.subNatNat (k + 1) 1)
  have e : 1 - (k + 1) = 0 := (Nat.succ_sub_succ 0 k).trans (Nat.zero_sub k)
  unfold Int.subNatNat
  rw [e]
  exact Int.NonNeg.mk _

theorem bltOfNat {d : Nat} : ∀ {z : Int} (k : Nat) (h1 : d ≠ 0) (h2 : z.natAbs.Coprime d),
    z = Int.ofNat k → Rat.blt ⟨z, d, h1, h2⟩ { num := 0 } = false
  | _, 0, _, _, rfl => rfl
  | _, k + 1, _, _, rfl => by
    show (if (decide ((0 : Int) < Int.ofNat (k + 1)) && true) = true then false
      else decide (Int.ofNat (k + 1) * ((1 : Nat) : Int) < 0 * (d : Int))) = false
    rw [decide_eq_true (posSucc k)]
    rfl

end AxFree

theorem trivial_inequality_x_pow_2_ge_0_ver_rat (x : Rat) :
    RatPow x 2 ≥ { num := 0 } := by
  have hpos := Nat.pos_of_ne_zero x.den_nz
  have hden : x.den ^ 2 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos Nat.one_pos hpos) hpos)
  have hred : (x.num ^ 2).natAbs.Coprime (x.den ^ 2) := by
    rw [AxFree.intSq]; exact AxFree.coprimeSq x.reduced
  have e : RatPow x 2 = ⟨x.num ^ 2, x.den ^ 2, hden, hred⟩ := dite_eq_left ⟨hden, hred⟩
  rw [e]
  show Rat.blt ⟨x.num ^ 2, x.den ^ 2, hden, hred⟩ { num := 0 } = false
  exact AxFree.bltOfNat _ hden hred (AxFree.intSq x.num)

/-- info: 'trivial_inequality_x_pow_2_ge_0_ver_rat' does not depend on any axioms -/
#guard_msgs in
#print axioms trivial_inequality_x_pow_2_ge_0_ver_rat
