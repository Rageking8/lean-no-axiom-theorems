def RatPow (q : Rat) (n : Nat) : Rat :=
  if h : _ ∧ _ then ⟨q.num ^ n, q.den ^ n, h.1, h.2⟩ else q

namespace AxFree

/-! ### Basic arithmetic, re-proved without `propext` -/

theorem mulAssoc (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 =>
    (congrArg (· + a * b) (mulAssoc a b c)).trans (Nat.left_distrib a (b * c) b).symm

theorem addCancel : ∀ (a : Nat) {b c : Nat}, a + b = a + c → b = c
  | 0, b, c, h => (Nat.zero_add b).symm.trans (h.trans (Nat.zero_add c))
  | a + 1, b, c, h =>
    addCancel a (Nat.succ.inj
      ((Nat.succ_add a b).symm.trans (h.trans (Nat.succ_add a c))))

theorem subAdd : ∀ (x y : Nat), y ≤ x → y + (x - y) = x
  | x, 0, _ => Nat.zero_add x
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | x + 1, y + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_add]
    exact congrArg Nat.succ (subAdd x y (Nat.le_of_succ_le_succ h))

theorem dvdMulRight {d a : Nat} (h : d ∣ a) (b : Nat) : d ∣ a * b :=
  h.elim fun c hc => ⟨c * b, by rw [hc, mulAssoc]⟩

theorem dvdTrans {a b c : Nat} (h : a ∣ b) (h' : b ∣ c) : a ∣ c :=
  h'.elim fun k hk => hk ▸ dvdMulRight h k

theorem dvdAdd {d a b : Nat} : d ∣ a → d ∣ b → d ∣ a + b
  | ⟨u, hu⟩, ⟨v, hv⟩ => ⟨u + v, by rw [hu, hv, Nat.left_distrib]⟩

theorem dvdOfAdd {d a b : Nat} : d ∣ a + b → d ∣ a → d ∣ b
  | ⟨u, hu⟩, ⟨v, hv⟩ => by
    rw [hv] at hu
    cases Nat.le_total v u with
    | inl h =>
      refine ⟨u - v, addCancel (d * v) ?_⟩
      rw [hu, ← Nat.left_distrib, subAdd u v h]
    | inr h =>
      refine ⟨0, ?_⟩
      have e : d * u + (d * (v - u) + b) = d * u + 0 := by
        rw [← Nat.add_assoc, ← Nat.left_distrib, subAdd v u h]; exact hu
      have e' := addCancel _ e
      cases b with
      | zero => rfl
      | succ b => exact Nat.noConfusion e'

theorem dvdOne {d : Nat} : d ∣ 1 → d = 1
  | ⟨c, hc⟩ => by
    match d, c, hc with
    | 0, c, hc => rw [Nat.zero_mul] at hc; exact Nat.noConfusion hc
    | 1, _, _ => rfl
    | d + 2, 0, hc => exact Nat.noConfusion hc
    | d + 2, c + 1, hc => exact Nat.noConfusion (Nat.succ.inj hc)

/-! ### Euclidean division -/

theorem modGo (y : Nat) (hy : 0 < y) : ∀ (fuel x : Nat) (h : x < fuel),
    ∃ q, x = y * q + Nat.modCore.go y hy fuel x h
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, x, h => by
    show ∃ q, x = y * q + (dite (y ≤ x) (fun _ => Nat.modCore.go y hy fuel (x - y) _) (fun _ => x))
    cases Nat.decLe y x with
    | isTrue hle =>
      rw [dite_eq_left hle]
      refine (modGo y hy fuel (x - y) (Nat.div_rec_fuel_lemma hy hle h)).elim fun q hq => ⟨q + 1, ?_⟩
      show x = y * q + y + _
      rw [Nat.add_comm (y * q) y, Nat.add_assoc, ← hq, subAdd x y hle]
    | isFalse hle =>
      rw [dite_eq_right hle]
      exact ⟨0, (Nat.zero_add x).symm⟩

theorem modSpec (x y : Nat) (hy : 0 < y) : ∃ q, x = y * q + x % y := by
  cases x with
  | zero => exact ⟨0, rfl⟩
  | succ x =>
    show ∃ q, x + 1 = y * q + (if y ≤ x + 1 then Nat.modCore (x + 1) y else x + 1)
    cases Nat.decLe y (x + 1) with
    | isTrue hle =>
      rw [ite_eq_left hle]
      delta Nat.modCore
      rw [dite_eq_left hy]
      exact modGo y hy _ _ _
    | isFalse hle =>
      rw [ite_eq_right hle]
      exact ⟨0, (Nat.zero_add _).symm⟩

/-! ### Unfolding `Nat.gcd` without `funext` -/

/-- Structurally recursive (fuelled) gcd. -/
def gf : Nat → Nat → Nat → Nat
  | 0, _, n => n
  | k + 1, m, n => if m = 0 then n else gf k (n % m) m

theorem gfCongr : ∀ (k k' m n : Nat), m < k → m < k' → gf k m n = gf k' m n
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _ + 1, 0, _, _, _ => rfl
  | k + 1, k' + 1, m + 1, n, h, h' =>
    have hr : n % (m + 1) < m + 1 := Nat.mod_lt n (Nat.succ_pos m)
    gfCongr k k' (n % (m + 1)) (m + 1)
      (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ h))
      (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ h'))

/-- One step of the functional defining `Nat.gcd`. -/
abbrev F (x : (_ : Nat) ×' Nat)
    (a : (y : (_ : Nat) ×' Nat) → InvImage (· < ·) (fun x : (_ : Nat) ×' Nat => x.1) y x → Nat) :
    Nat :=
  if h : x.1 = 0 then x.2 else
    a ⟨x.2 % x.1, x.1⟩ (Nat.mod_lt _ (Nat.pos_of_ne_zero h))

theorem goEq : ∀ (k m n : Nat) (h : m < k),
    WellFounded.Nat.fix.go (motive := fun _ => Nat)
      (fun x : (_ : Nat) ×' Nat => x.1) F k ⟨m, n⟩ h = gf k m n
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _ => rfl
  | k + 1, m + 1, n, _ => goEq k (n % (m + 1)) (m + 1) _

theorem gcdEq (m n : Nat) : Nat.gcd m n = gf (m + 1) m n := by
  have key : ∀ (k m n : Nat),
      Nat.rec (motive := fun _ => (_ : Nat) ×' Nat → Nat)
        (fun x => WellFounded.Nat.fix.go (motive := fun _ => Nat)
          (fun x : (_ : Nat) ×' Nat => x.1) F (x.1 + 1) x (Nat.lt_succ_self _))
        (fun _ ih x => F x fun y _ => ih y) k ⟨m, n⟩ = gf (m + 1) m n := by
    intro k
    induction k with
    | zero => exact fun m n => goEq (m + 1) m n _
    | succ k ih =>
      intro m n
      cases m with
      | zero => rfl
      | succ m =>
        exact (ih (n % (m + 1)) (m + 1)).trans
          (gfCongr _ _ _ _ (Nat.lt_succ_self _) (Nat.mod_lt n (Nat.succ_pos m)))
  delta Nat.gcd Nat.gcd._unary WellFounded.Nat.fix
  exact key (WellFounded.Nat.eager (m + 1)) m n

/-! ### The gcd is a (scaled) greatest common divisor -/

theorem gfSpec : ∀ (k m n : Nat), m < k →
    gf k m n ∣ m ∧ gf k m n ∣ n ∧ ∀ c d, d ∣ c * m → d ∣ c * n → d ∣ c * gf k m n
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, n, _ => ⟨⟨0, rfl⟩, ⟨1, (Nat.mul_one n).symm⟩, fun _ _ _ h => h⟩
  | k + 1, m + 1, n, h => by
    have hr : n % (m + 1) < m + 1 := Nat.mod_lt n (Nat.succ_pos m)
    have ih := gfSpec k (n % (m + 1)) (m + 1) (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ h))
    show gf k (n % (m + 1)) (m + 1) ∣ m + 1 ∧ gf k (n % (m + 1)) (m + 1) ∣ n ∧
      ∀ c d, d ∣ c * (m + 1) → d ∣ c * n → d ∣ c * gf k (n % (m + 1)) (m + 1)
    refine (modSpec n (m + 1) (Nat.succ_pos m)).elim fun q hq => ⟨ih.2.1, ?_, ?_⟩
    · have := dvdAdd (dvdMulRight ih.2.1 q) ih.1
      exact this.elim fun w hw => ⟨w, hq.trans hw⟩
    · intro c d h1 h2
      refine ih.2.2 c d (dvdOfAdd (a := c * (m + 1) * q) ?_ (dvdMulRight h1 q)) h1
      rw [mulAssoc, ← Nat.left_distrib, ← hq]
      exact h2

theorem gcdSpec (m n : Nat) :
    Nat.gcd m n ∣ m ∧ Nat.gcd m n ∣ n ∧
      ∀ c d, d ∣ c * m → d ∣ c * n → d ∣ c * Nat.gcd m n := by
  rw [gcdEq]; exact gfSpec _ _ _ (Nat.lt_succ_self m)

/-! ### Squares of coprime numbers are coprime -/

theorem coprimeSqLeft {a b : Nat} (h : Nat.gcd a b = 1) : Nat.gcd (a * a) b = 1 := by
  have s := gcdSpec (a * a) b
  have t := (gcdSpec a b).2.2
  rw [h] at t
  -- `g ∣ a * a` and `g ∣ a * b`, so `g ∣ a`; together with `g ∣ b` this gives `g ∣ 1`.
  have ha : Nat.gcd (a * a) b ∣ a * 1 :=
    t a _ s.1 (by rw [Nat.mul_comm a b]; exact dvdMulRight s.2.1 a)
  have h1 := t 1 (Nat.gcd (a * a) b)
    (by rw [Nat.mul_comm 1 a]; exact ha) (by rw [Nat.one_mul]; exact s.2.1)
  exact dvdOne h1

theorem coprimeSymm {a b : Nat} (h : Nat.gcd a b = 1) : Nat.gcd b a = 1 := by
  have s := gcdSpec b a
  have t := (gcdSpec a b).2.2 1 (Nat.gcd b a)
    (by rw [Nat.one_mul]; exact s.2.1) (by rw [Nat.one_mul]; exact s.1)
  rw [h] at t
  exact dvdOne t

theorem coprimeSq {a b : Nat} (h : Nat.gcd a b = 1) : Nat.gcd (a ^ 2) (b ^ 2) = 1 := by
  have e : ∀ c : Nat, c ^ 2 = c * c := fun c => congrArg (· * c) (Nat.one_mul c)
  rw [e, e]
  exact coprimeSymm (coprimeSqLeft (coprimeSymm (coprimeSqLeft h)))

theorem intSq : ∀ z : Int, z ^ 2 = Int.ofNat (z.natAbs ^ 2)
  | .ofNat _ => rfl
  | .negSucc _ => rfl

theorem posSucc (k : Nat) : (0 : Int) < Int.ofNat (k + 1) := by
  show Int.NonNeg (Int.subNatNat (k + 1) 1)
  have e : 1 - (k + 1) = 0 := (Nat.succ_sub_succ 0 k).trans (Nat.zero_sub k)
  unfold Int.subNatNat
  rw [e]
  exact Int.NonNeg.mk _

end AxFree

theorem trivial_inequality_x_pow_2_ge_0_ver_rat (x : Rat) :
    RatPow x 2 ≥ { num := 0 } := by
  have hden : x.den ^ 2 ≠ 0 :=
    Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos Nat.one_pos (Nat.pos_of_ne_zero x.den_nz))
      (Nat.pos_of_ne_zero x.den_nz))
  have hred : (x.num ^ 2).natAbs.Coprime (x.den ^ 2) := by
    rw [AxFree.intSq]; exact AxFree.coprimeSq x.reduced
  have e : RatPow x 2 = ⟨x.num ^ 2, x.den ^ 2, hden, hred⟩ := dite_eq_left ⟨hden, hred⟩
  rw [e]
  show Rat.blt ⟨x.num ^ 2, x.den ^ 2, hden, hred⟩ { num := 0 } = false
  have nonneg : ∀ (z : Int) (k d : Nat) (h1 : d ≠ 0) (h2 : z.natAbs.Coprime d),
      z = Int.ofNat k → Rat.blt ⟨z, d, h1, h2⟩ { num := 0 } = false := by
    intro z k d h1 h2 hz
    subst hz
    cases k with
    | zero => rfl
    | succ k =>
      have p : (0 : Int) < Int.ofNat (k + 1) := AxFree.posSucc k
      show (if (decide ((0 : Int) < Int.ofNat (k + 1)) && true) = true then false
        else decide (Int.ofNat (k + 1) * ((1 : Nat) : Int) < 0 * (d : Int))) = false
      rw [decide_eq_true p]
      rfl
  exact nonneg _ _ _ hden hred (AxFree.intSq x.num)

/-- info: 'trivial_inequality_x_pow_2_ge_0_ver_rat' does not depend on any axioms -/
#guard_msgs in
#print axioms trivial_inequality_x_pow_2_ge_0_ver_rat
