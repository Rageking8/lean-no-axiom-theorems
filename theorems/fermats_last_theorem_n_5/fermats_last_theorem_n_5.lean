namespace FLT5

/-! ## Integer ring laws, proved without axioms -/

abbrev sn (a b : Nat) : Int := Int.subNatNat a b

theorem nsub_add (n k : Nat) : n - (n + k) = 0 := by
  induction n with
  | zero => exact Nat.zero_sub _
  | succ n ih => rw [Nat.succ_add, Nat.succ_sub_succ]; exact ih

theorem nadd_sub (n k : Nat) : (n + k) - n = k := by
  induction n with
  | zero => rw [Nat.zero_add]; exact Nat.sub_zero _
  | succ n ih => rw [Nat.succ_add, Nat.succ_sub_succ]; exact ih

theorem sn_pos (n k : Nat) : sn (n + k) n = (k : Int) := by
  have h := Int.subNatNat_of_sub_eq_zero (m := n + k) (n := n) (nsub_add n k)
  rw [nadd_sub] at h; exact h

theorem sn_neg (n k : Nat) : sn n (n + (k + 1)) = Int.negSucc k :=
  Int.subNatNat_of_sub_eq_succ (nadd_sub n (k + 1))

theorem sn_cases (a b : Nat) : (∃ k, a = b + k) ∨ (∃ k, b = a + (k + 1)) := by
  cases Nat.lt_or_ge a b with
  | inl h => obtain ⟨k, hk⟩ := Nat.exists_add_eq_of_le h
             exact Or.inr ⟨k, by rw [← hk, Nat.succ_add]; rfl⟩
  | inr h => obtain ⟨k, hk⟩ := Nat.exists_add_eq_of_le h
             exact Or.inl ⟨k, hk.symm⟩

theorem sn_cancel (t a b : Nat) : sn (t + a) (t + b) = sn a b := by
  cases sn_cases a b with
  | inl h => obtain ⟨k, rfl⟩ := h; rw [← Nat.add_assoc, sn_pos, sn_pos]
  | inr h => obtain ⟨k, rfl⟩ := h; rw [← Nat.add_assoc, sn_neg, sn_neg]

theorem sn_add (a b c d : Nat) : sn a b + sn c d = sn (a + c) (b + d) := by
  cases sn_cases a b with
  | inl h =>
    obtain ⟨k, rfl⟩ := h
    cases sn_cases c d with
    | inl h => obtain ⟨l, rfl⟩ := h
               rw [sn_pos, sn_pos, Nat.add_add_add_comm, sn_pos]; rfl
    | inr h => obtain ⟨l, rfl⟩ := h
               rw [sn_pos, sn_neg, Nat.add_right_comm, ← Nat.add_assoc b, sn_cancel]; rfl
  | inr h =>
    obtain ⟨k, rfl⟩ := h
    cases sn_cases c d with
    | inl h => obtain ⟨l, rfl⟩ := h
               rw [sn_pos, sn_neg, Nat.add_right_comm a, ← Nat.add_assoc a, sn_cancel]; rfl
    | inr h => obtain ⟨l, rfl⟩ := h
               rw [sn_neg, sn_neg, Nat.add_add_add_comm]
               have : k + 1 + (l + 1) = (k + l + 1) + 1 := by
                 rw [← Nat.add_assoc, Nat.add_right_comm k 1 l]
               rw [this, sn_neg]; rfl

theorem sn_rep (x : Int) : ∃ a b, x = sn a b := by
  cases x with
  | ofNat n => exact ⟨n, 0, by have := sn_pos 0 n; rw [Nat.zero_add] at this; exact this.symm⟩
  | negSucc n => exact ⟨0, n + 1, rfl⟩

theorem sn_nneg (a b : Nat) : -(sn a b) = sn b a := by
  cases sn_cases a b with
  | inl h =>
    obtain ⟨k, rfl⟩ := h
    rw [sn_pos]
    cases k with
    | zero => exact (sn_pos b 0).symm
    | succ k => rw [sn_neg]; rfl
  | inr h => obtain ⟨k, rfl⟩ := h; rw [sn_neg, sn_pos]; rfl

theorem iadd_comm (x y : Int) : x + y = y + x := by
  obtain ⟨a, b, rfl⟩ := sn_rep x
  obtain ⟨c, d, rfl⟩ := sn_rep y
  rw [sn_add, sn_add, Nat.add_comm a, Nat.add_comm b]

theorem iadd_assoc (x y z : Int) : x + y + z = x + (y + z) := by
  obtain ⟨a, b, rfl⟩ := sn_rep x
  obtain ⟨c, d, rfl⟩ := sn_rep y
  obtain ⟨e, f, rfl⟩ := sn_rep z
  rw [sn_add, sn_add, sn_add, sn_add, Nat.add_assoc, Nat.add_assoc]

theorem izero_add (x : Int) : 0 + x = x := by rw [iadd_comm]; exact Int.add_zero x

theorem iadd_neg (x : Int) : x + -x = 0 := by
  obtain ⟨a, b, rfl⟩ := sn_rep x
  rw [sn_nneg, sn_add, Nat.add_comm b a]; exact sn_pos (a + b) 0

theorem ineg_add (x y : Int) : -(x + y) = -x + -y := by
  obtain ⟨a, b, rfl⟩ := sn_rep x
  obtain ⟨c, d, rfl⟩ := sn_rep y
  rw [sn_add, sn_nneg, sn_nneg, sn_nneg, sn_add]

theorem cast_mul_sn (k a b : Nat) : (k : Int) * sn a b = sn (k * a) (k * b) := by
  cases sn_cases a b with
  | inl h => obtain ⟨j, rfl⟩ := h; rw [sn_pos, Nat.mul_add, sn_pos]; rfl
  | inr h =>
    obtain ⟨j, rfl⟩ := h
    rw [sn_neg, Int.ofNat_mul_negSucc, Nat.mul_add]
    have h := sn_cancel (k * a) 0 (k * (j + 1))
    rw [Nat.add_zero] at h
    rw [h]
    have h2 := sn_nneg (k * (j + 1)) 0
    have h3 := sn_pos 0 (k * (j + 1))
    rw [Nat.zero_add] at h3
    rw [h3] at h2; exact h2

theorem imul_comm (x y : Int) : x * y = y * x := by
  cases x with
  | ofNat m => cases y with
    | ofNat n => exact congrArg Int.ofNat (Nat.mul_comm m n)
    | negSucc n =>
      show (m : Int) * Int.negSucc n = Int.negSucc n * (m : Int)
      rw [Int.ofNat_mul_negSucc, Int.negSucc_mul_ofNat, Nat.mul_comm]
  | negSucc m => cases y with
    | ofNat n =>
      show Int.negSucc m * (n : Int) = (n : Int) * Int.negSucc m
      rw [Int.ofNat_mul_negSucc, Int.negSucc_mul_ofNat, Nat.mul_comm]
    | negSucc n =>
      rw [Int.negSucc_mul_negSucc, Int.negSucc_mul_negSucc]
      exact congrArg Int.ofNat (Nat.mul_comm m.succ n.succ)

theorem cast_mul_neg (k : Nat) (y : Int) : (k : Int) * -y = -((k : Int) * y) := by
  obtain ⟨c, d, rfl⟩ := sn_rep y
  rw [sn_nneg, cast_mul_sn, cast_mul_sn, sn_nneg]

theorem negcast_mul (k : Nat) (y : Int) : (-(k : Int)) * y = -((k : Int) * y) := by
  cases y with
  | ofNat n =>
    show (-(k : Int)) * (n : Int) = -((k : Int) * (n : Int))
    rw [imul_comm, cast_mul_neg, imul_comm]
  | negSucc n =>
    cases k with
    | zero =>
      show (0 : Int) * Int.negSucc n = -((0 : Int) * Int.negSucc n)
      rw [imul_comm, Int.mul_zero]; rfl
    | succ k =>
      show Int.negSucc k * Int.negSucc n = _
      rw [Int.negSucc_mul_negSucc, Int.ofNat_mul_negSucc, Int.neg_neg]; rfl

theorem ineg_mul (x y : Int) : (-x) * y = -(x * y) := by
  obtain ⟨k, h | h⟩ := Int.eq_nat_or_neg x
  · rw [h, negcast_mul]
  · rw [h, Int.neg_neg, negcast_mul, Int.neg_neg]

theorem imul_neg (x y : Int) : x * -y = -(x * y) := by
  rw [imul_comm, ineg_mul, imul_comm]

theorem imul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  have key : ∀ k : Nat, (k : Int) * (y + z) = (k : Int) * y + (k : Int) * z := by
    intro k
    obtain ⟨a, b, rfl⟩ := sn_rep y
    obtain ⟨c, d, rfl⟩ := sn_rep z
    rw [sn_add, cast_mul_sn, cast_mul_sn, cast_mul_sn, sn_add, Nat.mul_add, Nat.mul_add]
  obtain ⟨k, h | h⟩ := Int.eq_nat_or_neg x
  · rw [h]; exact key k
  · rw [h, ineg_mul, ineg_mul, ineg_mul, key, ineg_add]

theorem nmul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem imul_assoc (x y z : Int) : x * y * z = x * (y * z) := by
  have k1 : ∀ a b c : Nat, (a : Int) * b * c = a * ((b : Int) * c) := fun a b c =>
    congrArg Int.ofNat (nmul_assoc a b c)
  have k2 : ∀ (a b : Nat) (z : Int), (a : Int) * b * z = a * ((b : Int) * z) := by
    intro a b z
    obtain ⟨c, h | h⟩ := Int.eq_nat_or_neg z
    · rw [h, k1]
    · rw [h, imul_neg, imul_neg, imul_neg, k1]
  have k3 : ∀ (a : Nat) (y z : Int), (a : Int) * y * z = a * (y * z) := by
    intro a y z
    obtain ⟨c, h | h⟩ := Int.eq_nat_or_neg y
    · rw [h, k2]
    · rw [h, imul_neg, ineg_mul, ineg_mul, imul_neg, k2]
  obtain ⟨c, h | h⟩ := Int.eq_nat_or_neg x
  · rw [h, k3]
  · rw [h, ineg_mul, ineg_mul, ineg_mul, k3]

/-! ## Commutative rings and a reflective polynomial identity checker -/

class CR (R : Type) extends Add R, Mul R, Neg R, Sub R, Zero R, One R where
  sm : Int → R → R
  add_assoc : ∀ x y z : R, x + y + z = x + (y + z)
  add_comm : ∀ x y : R, x + y = y + x
  zero_add : ∀ x : R, 0 + x = x
  add_neg : ∀ x : R, x + -x = 0
  mul_assoc : ∀ x y z : R, x * y * z = x * (y * z)
  mul_comm : ∀ x y : R, x * y = y * x
  one_mul : ∀ x : R, 1 * x = x
  mul_add : ∀ x y z : R, x * (y + z) = x * y + x * z
  sub_eq : ∀ x y : R, x - y = x + -y
  neg_eq : ∀ x : R, -x = sm (-1) x
  zero_sm : ∀ x : R, sm 0 x = 0
  one_sm : ∀ x : R, sm 1 x = x
  add_sm : ∀ (k l : Int) (x : R), sm (k + l) x = sm k x + sm l x
  mul_sm : ∀ (k l : Int) (x : R), sm (k * l) x = sm k (sm l x)
  sm_mul : ∀ (k : Int) (x y : R), sm k x * y = sm k (x * y)
  sm_add : ∀ (k : Int) (x y : R), sm k (x + y) = sm k x + sm k y
  /-- numerals -/
  lit : Nat → R := fun n => sm (Int.ofNat n) 1
  lit_eq : ∀ n, lit n = sm (Int.ofNat n) 1 := by intro n; rfl

instance : CR Int where
  zero := 0
  one := 1
  sm := fun k x => k * x
  add_assoc := iadd_assoc
  add_comm := iadd_comm
  zero_add := izero_add
  add_neg := iadd_neg
  mul_assoc := imul_assoc
  mul_comm := imul_comm
  one_mul := Int.one_mul
  mul_add := imul_add
  sub_eq := fun _ _ => rfl
  neg_eq := Int.neg_eq_neg_one_mul
  zero_sm := fun x => (imul_comm 0 x).trans (Int.mul_zero x)
  one_sm := Int.one_mul
  add_sm := fun k l x => by
    show (k + l) * x = k * x + l * x
    rw [imul_comm, imul_add, imul_comm x k, imul_comm x l]
  mul_sm := imul_assoc
  sm_mul := imul_assoc
  sm_add := imul_add
  lit := Int.ofNat
  lit_eq := fun n => ((imul_comm _ _).trans (Int.one_mul (Int.ofNat n))).symm

section ring
variable {R : Type} [CR R]
open CR

/-- powers in a `CR` -/
def pw (x : R) : Nat → R
  | 0 => 1
  | n + 1 => pw x n * x

theorem mul_one' (x : R) : x * 1 = x := by rw [mul_comm]; exact one_mul x
theorem add_zero' (x : R) : x + 0 = x := by rw [add_comm]; exact zero_add x
theorem add_mul' (x y z : R) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]
theorem zero_mul' (x : R) : (0 : R) * x = 0 := by
  rw [← zero_sm (0 : R), sm_mul, zero_sm, zero_sm]
theorem mul_zero' (x : R) : x * (0 : R) = 0 := by rw [mul_comm]; exact zero_mul' x
theorem sm_zero' (k : Int) : sm k (0 : R) = 0 := by
  have h := mul_sm k 0 (0 : R)
  rw [zero_sm] at h
  rw [← h, Int.mul_zero, zero_sm]
theorem mul_sm' (k : Int) (x y : R) : x * sm k y = sm k (x * y) := by
  rw [mul_comm, sm_mul, mul_comm]
theorem mmc (a b c d : R) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [mul_assoc, mul_assoc, ← mul_assoc b, mul_comm b c, mul_assoc c]
theorem alc (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]
theorem pw_add (x : R) (m n : Nat) : pw x (m + n) = pw x m * pw x n := by
  induction n with
  | zero => exact (mul_one' _).symm
  | succ n ih => show pw x (m + n) * x = _ * (pw x n * x); rw [ih, mul_assoc]
theorem eq_of_sub (a b : R) (h : a + -b = 0) : a = b := by
  have : a + (-b + b) = b := by rw [← add_assoc, h, zero_add]
  rw [add_comm (-b) b, add_neg, add_zero'] at this; exact this

abbrev Mon := List Nat
abbrev Pol := List (Int × Mon)

inductive Ex where
  | var (n : Nat) | num (k : Int) | add (a b : Ex) | mul (a b : Ex)
  | neg (a : Ex) | sub (a b : Ex) | pow (a : Ex) (n : Nat)

instance : Add Ex := ⟨.add⟩
instance : Mul Ex := ⟨.mul⟩
instance : Neg Ex := ⟨.neg⟩
instance : Sub Ex := ⟨.sub⟩
/-- own power notation (core's `Int.pow` does not unfold well) -/
class HP (α : Type) where
  p : α → Nat → α
infixr:75 " ^. " => HP.p
instance (priority := low) : HP R := ⟨pw⟩
instance : HP Ex := ⟨.pow⟩
instance (n : Nat) : OfNat Ex n := ⟨.num (Int.ofNat n)⟩

def getv : List R → Nat → R
  | [], _ => 1
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getv xs n

/-- numerals; `0` and `1` are the actual zero and one of the ring -/
def numN : Nat → R
  | 0 => 0
  | 1 => 1
  | n + 2 => lit (n + 2)
def numd : Int → R
  | .ofNat n => numN n
  | .negSucc n => sm (.negSucc n) 1

theorem numd_eq (k : Int) : (numd k : R) = sm k 1 := by
  match k with
  | .ofNat 0 => exact (zero_sm _).symm
  | .ofNat 1 => exact (one_sm _).symm
  | .ofNat (n + 2) => exact lit_eq _
  | .negSucc n => rfl

def Ex.den (c : List R) : Ex → R
  | .var n => getv c n
  | .num k => numd k
  | .add a b => a.den c + b.den c
  | .mul a b => a.den c * b.den c
  | .neg a => - a.den c
  | .sub a b => a.den c - b.den c
  | .pow a n => a.den c ^. n

def dm : List R → Mon → R
  | _, [] => 1
  | [], _ :: _ => 1
  | x :: xs, e :: es => pw x e * dm xs es

def dp (c : List R) : Pol → R
  | [] => 0
  | (k, m) :: p => sm k (dm c m) + dp c p

def mmul : Mon → Mon → Mon
  | [], m => m
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: mmul as bs

theorem dm_nil (c : List R) : dm c [] = 1 := by cases c <;> rfl

theorem dm_mul (c : List R) (m n : Mon) : dm c (mmul m n) = dm c m * dm c n := by
  induction m generalizing c n with
  | nil => rw [dm_nil, one_mul]; rfl
  | cons a as ih =>
    cases n with
    | nil => rw [dm_nil, mul_one']; rfl
    | cons b bs =>
      cases c with
      | nil => exact (one_mul (1 : R)).symm
      | cons x xs =>
        show pw x (a + b) * dm xs (mmul as bs) = (pw x a * dm xs as) * (pw x b * dm xs bs)
        rw [ih, pw_add, mmc]

/-- 0: less, 1: equal, 2: greater -/
def mcmp : Mon → Mon → Nat
  | [], [] => 1
  | [], _ :: _ => 0
  | _ :: _, [] => 2
  | a :: as, b :: bs => bif Nat.beq a b then mcmp as bs else bif Nat.ble a b then 0 else 2

theorem mcmp_eq : ∀ m n : Mon, Nat.beq (mcmp m n) 1 = true → m = n
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
    cases hab : Nat.beq a b with
    | true =>
      have e := Nat.eq_of_beq_eq_true hab
      have h' : Nat.beq (mcmp as bs) 1 = true := by
        have : mcmp (a :: as) (b :: bs) = mcmp as bs := by
          show (bif Nat.beq a b then _ else _) = _
          rw [hab]; rfl
        rw [this] at h; exact h
      rw [e, mcmp_eq as bs h']
    | false =>
      have : mcmp (a :: as) (b :: bs) = bif Nat.ble a b then 0 else 2 := by
        show (bif Nat.beq a b then _ else _) = _
        rw [hab]; rfl
      rw [this] at h
      cases hb : Nat.ble a b <;> rw [hb] at h <;> cases h

def isZ : Int → Bool
  | .ofNat n => Nat.beq n 0
  | .negSucc _ => false

theorem isZ_eq : ∀ k, isZ k = true → k = 0
  | .ofNat _, h => congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
  | .negSucc _, h => by cases h

def ins (k : Int) (m : Mon) : Pol → Pol
  | [] => [(k, m)]
  | (l, n) :: p =>
    bif Nat.beq (mcmp m n) 1 then (bif isZ (k + l) then p else (k + l, n) :: p)
    else bif Nat.beq (mcmp m n) 0 then (k, m) :: (l, n) :: p
    else (l, n) :: ins k m p

theorem dp_ins (c : List R) (k : Int) (m : Mon) (p : Pol) :
    dp c (ins k m p) = sm k (dm c m) + dp c p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨l, n⟩ := t
    show dp c (bif Nat.beq (mcmp m n) 1 then (bif isZ (k + l) then p else (k + l, n) :: p)
      else bif Nat.beq (mcmp m n) 0 then (k, m) :: (l, n) :: p else (l, n) :: ins k m p)
      = sm k (dm c m) + (sm l (dm c n) + dp c p)
    cases h1 : Nat.beq (mcmp m n) 1 with
    | true =>
      have e := mcmp_eq m n h1
      rw [e, ← add_assoc, ← add_sm]
      cases h2 : isZ (k + l) with
      | true => rw [isZ_eq _ h2, zero_sm, zero_add]; rfl
      | false => rfl
    | false =>
      cases h2 : Nat.beq (mcmp m n) 0 with
      | true => rfl
      | false =>
        show sm l (dm c n) + dp c (ins k m p) = _
        rw [ih, alc]

def padd : Pol → Pol → Pol
  | [], q => q
  | (k, m) :: p, q => ins k m (padd p q)

theorem dp_add (c : List R) (p q : Pol) : dp c (padd p q) = dp c p + dp c q := by
  induction p with
  | nil => exact (zero_add _).symm
  | cons t p ih =>
    obtain ⟨k, m⟩ := t
    show dp c (ins k m (padd p q)) = sm k (dm c m) + dp c p + dp c q
    rw [dp_ins, ih, add_assoc]

/-- `acc + k·m·q` -/
def pmt (k : Int) (m : Mon) (acc : Pol) : Pol → Pol
  | [] => acc
  | (l, n) :: q => ins (k * l) (mmul m n) (pmt k m acc q)

theorem dp_pmt (c : List R) (k : Int) (m : Mon) (acc q : Pol) :
    dp c (pmt k m acc q) = sm k (dm c m) * dp c q + dp c acc := by
  induction q with
  | nil => show dp c acc = _ * 0 + _; rw [mul_zero', zero_add]
  | cons t q ih =>
    obtain ⟨l, n⟩ := t
    show dp c (ins (k * l) (mmul m n) (pmt k m acc q)) = _ * (sm l (dm c n) + dp c q) + _
    rw [dp_ins, ih, dm_mul, mul_add, sm_mul k, sm_mul k, mul_sm' l, ← mul_sm, add_assoc]

def pmul : Pol → Pol → Pol
  | [], _ => []
  | (k, m) :: p, q => pmt k m (pmul p q) q

theorem dp_mul (c : List R) (p q : Pol) : dp c (pmul p q) = dp c p * dp c q := by
  induction p with
  | nil => exact (zero_mul' _).symm
  | cons t p ih =>
    obtain ⟨k, m⟩ := t
    show dp c (pmt k m (pmul p q) q) = (sm k (dm c m) + dp c p) * dp c q
    rw [dp_pmt, ih, add_mul']

def pneg : Pol → Pol
  | [] => []
  | (k, m) :: p => (-1 * k, m) :: pneg p

theorem dp_neg (c : List R) (p : Pol) : dp c (pneg p) = - dp c p := by
  induction p with
  | nil => show (0 : R) = -0; rw [neg_eq (0 : R), sm_zero']
  | cons t p ih =>
    obtain ⟨k, m⟩ := t
    show sm (-1 * k) (dm c m) + dp c (pneg p) = -(sm k (dm c m) + dp c p)
    rw [ih, neg_eq (dp c p), neg_eq (_ + _), sm_add, mul_sm]

def ppow (p : Pol) : Nat → Pol
  | 0 => [(1, [])]
  | n + 1 => pmul p (ppow p n)

theorem dp_pow (c : List R) (p : Pol) (n : Nat) : dp c (ppow p n) = pw (dp c p) n := by
  induction n with
  | zero => show sm 1 (dm c []) + 0 = 1; rw [dm_nil, one_sm, add_zero']
  | succ n ih => show dp c (pmul p (ppow p n)) = pw _ n * _; rw [dp_mul, ih, mul_comm]

def vmon : Nat → Mon
  | 0 => [1]
  | n + 1 => 0 :: vmon n

theorem dm_var (c : List R) (n : Nat) : dm c (vmon n) = getv c n := by
  induction n generalizing c with
  | zero =>
    cases c with
    | nil => rfl
    | cons x xs => show pw x 1 * dm xs [] = x; rw [dm_nil, mul_one']; exact one_mul x
  | succ n ih =>
    cases c with
    | nil => rfl
    | cons x xs => show 1 * dm xs (vmon n) = _; rw [ih, one_mul]; rfl

def Ex.nf : Ex → Pol
  | .var n => [(1, vmon n)]
  | .num k => bif isZ k then [] else [(k, [])]
  | .add a b => padd a.nf b.nf
  | .mul a b => pmul a.nf b.nf
  | .neg a => pneg a.nf
  | .sub a b => padd a.nf (pneg b.nf)
  | .pow a n => ppow a.nf n

theorem nf_den (c : List R) (e : Ex) : dp c e.nf = e.den c := by
  induction e with
  | var n => show sm 1 (dm c (vmon n)) + 0 = _; rw [add_zero', one_sm, dm_var]; rfl
  | num k =>
    show dp c (bif isZ k then [] else [(k, [])]) = numd k
    rw [numd_eq]
    cases h : isZ k with
    | true => rw [isZ_eq k h, zero_sm]; rfl
    | false => show sm k (dm c []) + 0 = _; rw [add_zero', dm_nil]
  | add a b iha ihb => show dp c (padd _ _) = a.den c + b.den c; rw [dp_add, iha, ihb]
  | mul a b iha ihb => show dp c (pmul _ _) = a.den c * b.den c; rw [dp_mul, iha, ihb]
  | neg a iha => show dp c (pneg _) = - a.den c; rw [dp_neg, iha]
  | sub a b iha ihb =>
    show dp c (padd _ (pneg _)) = a.den c - b.den c
    rw [dp_add, dp_neg, iha, ihb, sub_eq]
  | pow a n iha => show dp c (ppow _ _) = pw (a.den c) n; rw [dp_pow, iha]

def chk (a b : Ex) : Bool :=
  match (Ex.sub a b).nf with
  | [] => true
  | _ :: _ => false

theorem sound (c : List R) (a b : Ex) (h : chk a b = true) : a.den c = b.den c := by
  have : (Ex.sub a b).nf = [] := by
    unfold chk at h
    cases h' : (Ex.sub a b).nf with
    | nil => rfl
    | cons t p => rw [h'] at h; cases h
  apply eq_of_sub
  rw [← sub_eq]
  have h2 := nf_den c (Ex.sub a b)
  rw [this] at h2
  exact h2.symm

end ring

/-- `poly% [x, y] L = R` proves the polynomial identity `L = R`. -/
syntax "poly%" "[" ident,* "]" term:51 " = " term:51 : term
macro_rules
  | `(poly% [$xs,*] $l = $r) => do
    let xa := xs.getElems
    let vs ← xa.mapIdxM fun i _ => `(Ex.var $(Lean.Syntax.mkNumLit (toString i)))
    `((sound [$xa,*] ((fun $xa* => ($l : Ex)) $vs*) ((fun $xa* => ($r : Ex)) $vs*)
        (by decide +kernel) : $l = $r))


/-! ## Linear combinations -/
section lc
variable {R : Type} [CR R]
open CR

theorem sub_zero_of_eq {a b : R} (h : a = b) : a - b = 0 := by rw [h, sub_eq, add_neg]
theorem eq_of_sub' {a b : R} (h : a - b = 0) : a = b := eq_of_sub a b (by rw [← sub_eq]; exact h)

theorem lc1 {a b c l r : R} (h : a = b) (e : l - r = c * (a - b)) : l = r :=
  eq_of_sub' (by rw [e, sub_zero_of_eq h, mul_zero'])
theorem lc2 {a b c a' b' c' l r : R} (h : a = b) (h' : a' = b')
    (e : l - r = c * (a - b) + c' * (a' - b')) : l = r :=
  eq_of_sub' (by rw [e, sub_zero_of_eq h, sub_zero_of_eq h', mul_zero', mul_zero', zero_add])
theorem lc3 {a b c a' b' c' a'' b'' c'' l r : R} (h : a = b) (h' : a' = b') (h'' : a'' = b'')
    (e : l - r = c * (a - b) + c' * (a' - b') + c'' * (a'' - b'')) : l = r :=
  eq_of_sub' (by rw [e, sub_zero_of_eq h, sub_zero_of_eq h', sub_zero_of_eq h'',
    mul_zero', mul_zero', mul_zero', zero_add, zero_add])

/-! ## Coprimality via Bezout, in any commutative ring -/

def Cop (a b : R) : Prop := ∃ u v : R, u * a + v * b = 1

theorem Cop.symm {a b : R} (h : Cop a b) : Cop b a := by
  obtain ⟨u, v, h⟩ := h
  exact ⟨v, u, by rw [CR.add_comm]; exact h⟩

theorem Cop.mul {a b c : R} (h : Cop a b) (h' : Cop a c) : Cop a (b * c) := by
  obtain ⟨u, v, h⟩ := h
  obtain ⟨s, t, h'⟩ := h'
  exact ⟨u * a * s + u * t * c + v * b * s, v * t,
    lc2 (c := s * a + t * c) (c' := 1) h h' (poly% [a, b, c, u, v, s, t]
      (u * a * s + u * t * c + v * b * s) * a + v * t * (b * c) - 1
        = (s * a + t * c) * (u * a + v * b - 1) + 1 * (s * a + t * c - 1))⟩

theorem Cop.of_mul {a b c : R} (h : Cop a (b * c)) : Cop a b := by
  obtain ⟨u, v, h⟩ := h
  exact ⟨u, v * c, lc1 (c := 1) h (poly% [a, b, c, u, v]
    u * a + v * c * b - 1 = 1 * (u * a + v * (b * c) - 1))⟩

theorem Cop.pow5 {a b : R} (h : Cop a b) : Cop a (b ^. 5) := by
  have h2 := h.mul h
  have h4 := (h2.mul h2).mul h
  have e : b ^. 5 = b * b * (b * b) * b := poly% [b] b ^. 5 = b * b * (b * b) * b
  rw [e]; exact h4

theorem Cop.of_pow5 {a b : R} (h : Cop a (b ^. 5)) : Cop a b := by
  have e : b ^. 5 = b * b ^. 4 := poly% [b] b ^. 5 = b * b ^. 4
  rw [e] at h; exact h.of_mul

/-- `b ≡ b' (mod a)` keeps coprimality -/
theorem Cop.shift {a b : R} (h : Cop a b) (k : R) : Cop a (b + a * k) := by
  obtain ⟨u, v, h⟩ := h
  exact ⟨u - v * k, v, lc1 (c := 1) h (poly% [a, b, k, u, v]
    (u - v * k) * a + v * (b + a * k) - 1 = 1 * (u * a + v * b - 1))⟩

theorem gauss {a b c k : R} (h : Cop a c) (e : b * c = a * k) : ∃ d, b = a * d := by
  obtain ⟨u, v, h⟩ := h
  exact ⟨u * b + v * k, lc2 (c := - b) (c' := v) h e (poly% [a, b, c, k, u, v]
    b - a * (u * b + v * k) = - b * (u * a + v * c - 1) + v * (b * c - a * k))⟩

def Bez (R : Type) [CR R] : Prop := ∀ a b : R, ∃ d u v p q : R,
  d = u * a + v * b ∧ a = d * p ∧ b = d * q

theorem bez_of (sz : R → Nat) (h0 : ∀ b : R, sz b = 0 → b = 0)
    (hd : ∀ a b : R, sz b ≠ 0 → ∃ q r, a = q * b + r ∧ sz r < sz b) : Bez R := by
  have main : ∀ n : Nat, ∀ a b : R, sz b ≤ n → ∃ d u v p q : R,
      d = u * a + v * b ∧ a = d * p ∧ b = d * q := by
    intro n
    induction n with
    | zero =>
      intro a b h
      have hb := h0 b (Nat.eq_zero_of_le_zero h)
      refine ⟨a, 1, 0, 1, 0, ?_, ?_, ?_⟩
      · exact poly% [a, b] a = 1 * a + 0 * b
      · exact poly% [a] a = a * 1
      · rw [hb, mul_zero']
    | succ n ih =>
      intro a b h
      cases Nat.eq_zero_or_pos (sz b) with
      | inl z => exact (by
          have hb := h0 b z
          refine ⟨a, 1, 0, 1, 0, ?_, ?_, ?_⟩
          · exact poly% [a, b] a = 1 * a + 0 * b
          · exact poly% [a] a = a * 1
          · rw [hb, mul_zero'])
      | inr z =>
        obtain ⟨q, r, e, hr⟩ := hd a b (fun h => by rw [h] at z; exact Nat.lt_irrefl 0 z)
        obtain ⟨d, u, v, p, p', h1, h2, h3⟩ :=
          ih b r (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hr h))
        refine ⟨d, v, u - v * q, q * p + p', p, ?_, ?_, h2⟩
        · exact lc2 (c := 1) (c' := - v) h1 e (poly% [a, b, d, q, r, u, v]
            d - (v * a + (u - v * q) * b) = 1 * (d - (u * b + v * r)) + - v * (a - (q * b + r)))
        · exact lc3 (c := 1) (c' := q) (c'' := 1) e h2 h3 (poly% [a, b, d, q, r, p, p']
            a - d * (q * p + p') = 1 * (a - (q * b + r)) + q * (b - d * p) + 1 * (r - d * p'))
  intro a b
  exact main (sz b) a b (Nat.le_refl _)

/-- If `a * b = w⁵` with `a, b` coprime, then `a` is associated to a fifth power. -/
theorem fifth (B : Bez R) {a b w : R} (h : Cop a b) (e : a * b = w ^. 5) :
    ∃ d s t : R, a = d ^. 5 * s ∧ d ^. 5 = a * t := by
  obtain ⟨d, u, v, p, q, hd, hp, hq⟩ := B a w
  -- `Cop (a⁴) b`
  have h4 : Cop b (a ^. 4) := by
    have h2 := h.symm.mul h.symm
    have h4 := h2.mul h2
    have e : a ^. 4 = a * a * (a * a) := poly% [a] a ^. 4 = a * a * (a * a)
    rw [e]; exact h4
  obtain ⟨x, y, hxy⟩ := h4
  -- a = a (x b + y a⁴) = x w⁵ + y a⁵ = d⁵ (x q⁵ + y p⁵)
  have e5 : w ^. 5 = d ^. 5 * q ^. 5 := by
    rw [hq]; exact poly% [d, q] (d * q) ^. 5 = d ^. 5 * q ^. 5
  have a5 : a ^. 5 = d ^. 5 * p ^. 5 := by
    have : (d * p) ^. 5 = d ^. 5 * p ^. 5 := poly% [d, p] (d * p) ^. 5 = d ^. 5 * p ^. 5
    rw [← hp] at this; exact this
  have e6 : a * b = d ^. 5 * q ^. 5 := e.trans e5
  -- d ≡ v w mod a, so d⁵ ≡ v⁵ w⁵ = v⁵ a b ≡ 0
  have s1 : ∃ k, d ^. 5 = (v * w) ^. 5 + a * k := by
    refine ⟨u * (d ^. 4 + d ^. 3 * (v * w) + d ^. 2 * (v * w) ^. 2
      + d * (v * w) ^. 3 + (v * w) ^. 4), ?_⟩
    exact lc1 (c := d ^. 4 + d ^. 3 * (v * w) + d ^. 2 * (v * w) ^. 2
        + d * (v * w) ^. 3 + (v * w) ^. 4)
      hd (poly% [a, d, u, v, w]
      d ^. 5 - ((v * w) ^. 5
        + a * (u * (d ^. 4 + d ^. 3 * (v * w) + d ^. 2 * (v * w) ^. 2
          + d * (v * w) ^. 3 + (v * w) ^. 4)))
      = (d ^. 4 + d ^. 3 * (v * w) + d ^. 2 * (v * w) ^. 2 + d * (v * w) ^. 3 + (v * w) ^. 4)
        * (d - (u * a + v * w)))
  obtain ⟨k, hk⟩ := s1
  refine ⟨d, x * q ^. 5 + y * p ^. 5, v ^. 5 * b + k, ?_, ?_⟩
  · exact lc3 (c := - a) (c' := x) (c'' := y) hxy e6 a5 (poly% [a, b, d, p, q, x, y]
      a - d ^. 5 * (x * q ^. 5 + y * p ^. 5) = - a * (x * b + y * a ^. 4 - 1)
        + x * (a * b - d ^. 5 * q ^. 5) + y * (a ^. 5 - d ^. 5 * p ^. 5))
  · exact lc2 (c := 1) (c' := - v ^. 5) hk e (poly% [a, b, d, k, v, w]
      d ^. 5 - a * (v ^. 5 * b + k) = 1 * (d ^. 5 - ((v * w) ^. 5 + a * k))
        + - v ^. 5 * (a * b - w ^. 5))

end lc

/-! ## Absolute values, cancellation, division in `ℤ` -/

abbrev ab (x : Int) : Nat := x.natAbs

theorem ab_mul (x y : Int) : ab (x * y) = ab x * ab y := by
  obtain ⟨a, h | h⟩ := Int.eq_nat_or_neg x <;> obtain ⟨b, h' | h'⟩ := Int.eq_nat_or_neg y
  · rw [h, h']; rfl
  · rw [h, h', imul_neg, ab, Int.natAbs_neg, ab, ab, Int.natAbs_neg]; rfl
  · rw [h, h', ineg_mul, ab, Int.natAbs_neg, ab, ab, Int.natAbs_neg]; rfl
  · rw [h, h', ineg_mul, imul_neg, Int.neg_neg, ab, ab, ab, Int.natAbs_neg, Int.natAbs_neg]; rfl

theorem ab_neg (x : Int) : ab (-x) = ab x := Int.natAbs_neg x

theorem ab_zero {x : Int} (h : ab x = 0) : x = 0 := by
  cases Int.natAbs_eq x with
  | inl e => rw [e]; rw [show x.natAbs = 0 from h]; rfl
  | inr e => rw [e]; rw [show x.natAbs = 0 from h]; rfl

theorem sn_ab_le (a b n : Nat) (ha : a ≤ n) (hb : b ≤ n) : ab (sn a b) ≤ n := by
  cases sn_cases a b with
  | inl h => obtain ⟨k, rfl⟩ := h; rw [sn_pos]
             exact Nat.le_trans (Nat.le_add_left k b) ha
  | inr h => obtain ⟨k, rfl⟩ := h; rw [sn_neg]
             exact Nat.le_trans (Nat.le_add_left (k + 1) a) hb

theorem ab_add (x y : Int) : ab (x + y) ≤ ab x + ab y := by
  obtain ⟨a, h | h⟩ := Int.eq_nat_or_neg x <;> obtain ⟨b, h' | h'⟩ := Int.eq_nat_or_neg y
  · rw [h, h']; exact Nat.le_refl _
  · have e : (a : Int) + -(b : Int) = sn a b := by
      have h1 := sn_pos 0 a; have h2 := sn_pos 0 b
      rw [Nat.zero_add] at h1 h2
      rw [← h1, ← h2, sn_nneg, sn_add, Nat.zero_add]; rfl
    rw [h, h', e, ab_neg]
    exact sn_ab_le _ _ _ (Nat.le_add_right a b) (Nat.le_add_left b a)
  · have e : -(a : Int) + (b : Int) = sn b a := by
      have h1 := sn_pos 0 a; have h2 := sn_pos 0 b
      rw [Nat.zero_add] at h1 h2
      rw [← h1, ← h2, sn_nneg, sn_add, Nat.zero_add]; rfl
    rw [h, h', e, ab_neg]
    exact sn_ab_le _ _ _ (Nat.le_add_left b a) (Nat.le_add_right a b)
  · rw [h, h', ← ineg_add, ab_neg, ab_neg, ab_neg]; exact Nat.le_refl _

theorem nmul_eq_zero {a b : Nat} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases Nat.eq_zero_or_pos a with
  | inl h => exact Or.inl h
  | inr ha => cases Nat.eq_zero_or_pos b with
    | inl h => exact Or.inr h
    | inr hb => have := Nat.mul_pos ha hb; rw [h] at this; exact absurd this (Nat.lt_irrefl 0)

theorem imul_eq_zero {x y : Int} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have h1 := ab_mul x y
  rw [h] at h1
  exact (nmul_eq_zero h1.symm).elim (fun h => Or.inl (ab_zero h)) (fun h => Or.inr (ab_zero h))

theorem icancel {k x y : Int} (hk : k ≠ 0) (h : k * x = k * y) : x = y := by
  have : k * (x - y) = 0 := lc1 (c := 1) h (poly% [k, x, y]
    k * (x - y) - 0 = 1 * (k * x - k * y))
  exact (imul_eq_zero this).elim (fun h => absurd h hk) eq_of_sub'

theorem ab_one {x : Int} (h : ab x = 1) : x = 1 ∨ x = -1 := by
  cases Int.natAbs_eq x with
  | inl e => left; rw [e]; rw [show x.natAbs = 1 from h]; rfl
  | inr e => right; rw [e]; rw [show x.natAbs = 1 from h]; rfl

theorem nmul_eq_one {a b : Nat} (h : a * b = 1) : a = 1 := by
  cases Nat.eq_zero_or_pos a with
  | inl z => rw [z, Nat.zero_mul] at h; exact absurd h (by decide)
  | inr pa =>
    cases Nat.eq_zero_or_pos b with
    | inl z => rw [z, Nat.mul_zero] at h; exact absurd h (by decide)
    | inr pb =>
      have := Nat.mul_le_mul_left a pb
      rw [h] at this
      have this : a * 1 ≤ 1 := this
      rw [Nat.mul_one] at this
      exact Nat.le_antisymm this pa

theorem unit_int {x y : Int} (h : x * y = 1) : x = 1 ∨ x = -1 := by
  have h1 := ab_mul x y
  rw [h] at h1
  exact ab_one (nmul_eq_one h1.symm)

theorem nle_of_add {a b c : Nat} (h : a + b ≤ a + c) : b ≤ c := by
  cases Nat.lt_or_ge c b with
  | inl h' => exact absurd h (Nat.not_le_of_lt (Nat.add_lt_add_left h' a))
  | inr h' => exact h'

theorem ndiv (m : Nat) (hm : 0 < m) (n : Nat) : ∃ q r, n = m * q + r ∧ r < m := by
  induction n with
  | zero => exact ⟨0, 0, rfl, hm⟩
  | succ n ih =>
    obtain ⟨q, r, e, h⟩ := ih
    cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt h) with
    | inl h' => exact ⟨q, r + 1, by rw [e]; rfl, h'⟩
    | inr h' => exact ⟨q + 1, 0, by rw [e, Nat.mul_succ, Nat.add_zero, ← h']; rfl, hm⟩

/-- division with remainder of absolute value at most half of the divisor -/
theorem bdiv (b : Int) (hb : ab b ≠ 0) (a : Int) :
    ∃ q r, a = q * b + r ∧ ab r + ab r ≤ ab b := by
  have pos : ∀ (m n : Nat), m ≠ 0 →
      ∃ q r : Int, (n : Int) = q * m + r ∧ ab r + ab r ≤ m := by
    intro m n hm
    obtain ⟨q, r, e, h⟩ := ndiv m (Nat.pos_of_ne_zero hm) n
    have e' : (n : Int) = m * q + r := by rw [e]; rfl
    cases Nat.le_total (r + r) m with
    | inl h' => exact ⟨q, r, by rw [e', imul_comm], h'⟩
    | inr h' =>
      obtain ⟨k, hk⟩ := Nat.exists_add_eq_of_le (Nat.le_of_lt h)
      have hk' : (r : Int) + k = m := by rw [← hk]; rfl
      refine ⟨q + 1, -(k : Int), ?_, ?_⟩
      · generalize (n : Int) = N at e' ⊢
        generalize (m : Int) = M at e' hk' ⊢
        generalize (q : Int) = Q at e' ⊢
        generalize (r : Int) = S at e' hk' ⊢
        generalize (k : Int) = K at hk' ⊢
        exact lc2 (c := 1) (c' := 1) e' hk' (poly% [N, M, Q, S, K]
          N - ((Q + 1) * M + -K) = 1 * (N - (M * Q + S)) + 1 * (S + K - M))
      · rw [ab_neg]
        show k + k ≤ m
        rw [← hk] at h' ⊢
        have := nle_of_add h'
        exact Nat.add_le_add_right this k
  obtain ⟨n, h | h⟩ := Int.eq_nat_or_neg a <;> obtain ⟨m, h' | h'⟩ := Int.eq_nat_or_neg b
  all_goals
    have hm : m ≠ 0 := by
      intro z; apply hb; rw [h', z]; rfl
    obtain ⟨q, r, e, hr⟩ := pos m n hm
  · exact ⟨q, r, by rw [h, h', e], by rw [h']; exact hr⟩
  · exact ⟨-q, r, by rw [h, h', e, imul_neg, ineg_mul, Int.neg_neg], by rw [h', ab_neg]; exact hr⟩
  · exact ⟨-q, -r, by rw [h, h', e, ineg_mul, ineg_add], by rw [h', ab_neg]; exact hr⟩
  · exact ⟨q, -r, by rw [h, h', e, imul_neg, ineg_add], by rw [h', ab_neg, ab_neg]; exact hr⟩

theorem lt_of_dbl {a b : Nat} (h : a + a ≤ b) (hb : b ≠ 0) : a < b := by
  cases Nat.eq_zero_or_pos a with
  | inl z => rw [z]; exact Nat.pos_of_ne_zero hb
  | inr p => exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right p) h

theorem bez_int : Bez Int := bez_of ab (fun _ h => ab_zero h) (fun a b hb => by
  obtain ⟨q, r, e, h⟩ := bdiv b hb a
  exact ⟨q, r, e, lt_of_dbl h hb⟩)

theorem int_fifth {a b w : Int} (ha : a ≠ 0) (h : Cop a b) (e : a * b = w ^. 5) :
    ∃ d, a = d ^. 5 := by
  obtain ⟨d, s, t, h1, h2⟩ := fifth bez_int h e
  have : a * (s * t) = a * 1 := lc2 (c := -1) (c' := -s) h1 h2 (poly% [a, d, s, t]
    a * (s * t) - a * 1 = -1 * (a - d ^. 5 * s) + -s * (d ^. 5 - a * t))
  cases unit_int (icancel ha this) with
  | inl hs => exact ⟨d, by rw [h1, hs]; exact poly% [d] d ^. 5 * 1 = d ^. 5⟩
  | inr hs => exact ⟨-d, by rw [h1, hs]; exact poly% [d] d ^. 5 * -1 = (-d) ^. 5⟩


/-! ## The ring `ℤ[φ]`, `φ² = φ + 1` -/

structure Zp where
  a : Int
  b : Int

namespace Zp
theorem ext' {a b c d : Int} (h : a = c) (h' : b = d) : Zp.mk a b = ⟨c, d⟩ := by rw [h, h']

instance : CR Zp where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.a + y.a, x.b + y.b⟩
  neg x := ⟨-x.a, -x.b⟩
  sub x y := ⟨x.a - y.a, x.b - y.b⟩
  mul x y := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
  sm k x := ⟨k * x.a, k * x.b⟩
  add_assoc := fun ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ => ext' (iadd_assoc a c e) (iadd_assoc b d f)
  add_comm := fun ⟨a, b⟩ ⟨c, d⟩ => ext' (iadd_comm a c) (iadd_comm b d)
  zero_add := fun ⟨a, b⟩ => ext' (izero_add a) (izero_add b)
  add_neg := fun ⟨a, b⟩ => ext' (iadd_neg a) (iadd_neg b)
  mul_assoc := fun ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ => ext'
    (poly% [a, b, c, d, e, f] (a * c + b * d) * e + (a * d + b * c + b * d) * f
      = a * (c * e + d * f) + b * (c * f + d * e + d * f))
    (poly% [a, b, c, d, e, f]
      (a * c + b * d) * f + (a * d + b * c + b * d) * e + (a * d + b * c + b * d) * f
      = a * (c * f + d * e + d * f) + b * (c * e + d * f) + b * (c * f + d * e + d * f))
  mul_comm := fun ⟨a, b⟩ ⟨c, d⟩ => ext'
    (poly% [a, b, c, d] a * c + b * d = c * a + d * b)
    (poly% [a, b, c, d] a * d + b * c + b * d = c * b + d * a + d * b)
  one_mul := fun ⟨a, b⟩ => ext'
    (poly% [a, b] 1 * a + 0 * b = a) (poly% [a, b] 1 * b + 0 * a + 0 * b = b)
  mul_add := fun ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ => ext'
    (poly% [a, b, c, d, e, f] a * (c + e) + b * (d + f) = a * c + b * d + (a * e + b * f))
    (poly% [a, b, c, d, e, f] a * (d + f) + b * (c + e) + b * (d + f)
      = a * d + b * c + b * d + (a * f + b * e + b * f))
  sub_eq := fun _ _ => rfl
  neg_eq := fun ⟨a, b⟩ => ext' (Int.neg_eq_neg_one_mul a) (Int.neg_eq_neg_one_mul b)
  zero_sm := fun ⟨a, b⟩ => ext' (CR.zero_sm a) (CR.zero_sm b)
  one_sm := fun ⟨a, b⟩ => ext' (CR.one_sm a) (CR.one_sm b)
  add_sm := fun k l ⟨a, b⟩ => ext' (CR.add_sm k l a) (CR.add_sm k l b)
  mul_sm := fun k l ⟨a, b⟩ => ext' (CR.mul_sm k l a) (CR.mul_sm k l b)
  sm_mul := fun k ⟨a, b⟩ ⟨c, d⟩ => ext'
    (poly% [k, a, b, c, d] (k * a) * c + (k * b) * d = k * (a * c + b * d))
    (poly% [k, a, b, c, d] (k * a) * d + (k * b) * c + (k * b) * d = k * (a * d + b * c + b * d))
  sm_add := fun k ⟨a, b⟩ ⟨c, d⟩ => ext' (imul_add k a c) (imul_add k b d)

theorem mul_mk (a b c d : Int) :
    (⟨a, b⟩ : Zp) * ⟨c, d⟩ = ⟨a * c + b * d, a * d + b * c + b * d⟩ := rfl

/-- norm -/
def N (x : Zp) : Int := x.a * x.a + x.a * x.b - x.b * x.b
/-- conjugate -/
def cj (x : Zp) : Zp := ⟨x.a + x.b, -x.b⟩

theorem N_mul (x y : Zp) : N (x * y) = N x * N y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  exact poly% [a, b, c, d]
    (a * c + b * d) * (a * c + b * d) + (a * c + b * d) * (a * d + b * c + b * d)
      - (a * d + b * c + b * d) * (a * d + b * c + b * d)
    = (a * a + a * b - b * b) * (c * c + c * d - d * d)

theorem N_cj (x : Zp) : N (cj x) = N x := by
  obtain ⟨a, b⟩ := x
  exact poly% [a, b] (a + b) * (a + b) + (a + b) * -b - -b * -b = a * a + a * b - b * b

theorem mul_cj (x : Zp) : x * cj x = ⟨N x, 0⟩ := by
  obtain ⟨a, b⟩ := x
  exact ext' (poly% [a, b] a * (a + b) + b * -b = a * a + a * b - b * b)
    (poly% [a, b] a * -b + b * (a + b) + b * -b = 0)

theorem p5 {R : Type} [CR R] (x : R) : x ^. 5 = (x * x) * (x * x) * x :=
  poly% [x] x ^. 5 = (x * x) * (x * x) * x

theorem N_p5 (x : Zp) : N (x ^. 5) = N x ^. 5 := by
  rw [p5, p5, N_mul, N_mul, N_mul]

/-- the quartic form `T` with `(a+bφ)⁵ = _ + 5bT φ` -/
def T (n b : Int) : Int := n * n + 5 * n * (b * b) + 5 * (b * b) * (b * b)

theorem p5_b (a b : Int) : ((⟨a, b⟩ : Zp) ^. 5).b = 5 * b * T (N ⟨a, b⟩) b := by
  rw [p5]
  exact poly% [a, b]
    ((a*a+b*b)*(a*a+b*b)+(a*b+b*a+b*b)*(a*b+b*a+b*b))*b
    +((a*a+b*b)*(a*b+b*a+b*b)+(a*b+b*a+b*b)*(a*a+b*b)+(a*b+b*a+b*b)*(a*b+b*a+b*b))*a
    +((a*a+b*b)*(a*b+b*a+b*b)+(a*b+b*a+b*b)*(a*a+b*b)+(a*b+b*a+b*b)*(a*b+b*a+b*b))*b
    = 5 * b * ((a*a+a*b-b*b) * (a*a+a*b-b*b) + 5 * (a*a+a*b-b*b) * (b * b) + 5 * (b * b) * (b * b))

/-! ### Norm descent -/

def ph : Zp := ⟨0, 1⟩
def ps : Zp := ⟨-1, 1⟩

theorem big {M c : Nat} {x : Int} (hc : c ≤ 1) (h : ab x = c) (e : x = ((M + 5 : Nat) : Int)) :
    False := by
  rw [e] at h
  have h : M + 5 = c := h
  rw [← h] at hc
  exact Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hc)

theorem bign {M c : Nat} {x : Int} (hc : c ≤ 1) (h : ab x = c) (e : -x = ((M + 5 : Nat) : Int)) :
    False := big hc (by rw [ab_neg]; exact h) e

section descent
variable (P : Zp → Prop) (h1 : ∀ x, P x → P (x * ph)) (h2 : ∀ x, P x → P (x * ps))
  (h3 : ∀ x, P x → P (-x)) (c : Nat) (hc : c ≤ 1) (h0 : ∀ u : Nat, u * u = c → P ⟨u, 0⟩)

theorem base (u : Nat) (h : ab (N ⟨u, 0⟩) = c) (h0 : ∀ u : Nat, u * u = c → P ⟨u, 0⟩) :
    P ⟨u, 0⟩ := by
  apply h0
  have e : N ⟨u, 0⟩ = ((u * u : Nat) : Int) := by
    show (u : Int) * u + u * 0 - 0 * 0 = (u : Int) * u
    generalize (u : Int) = U
    exact poly% [U] U * U + U * 0 - 0 * 0 = U * U
  rw [e] at h; exact h

include h1 h0 hc in
theorem desc_pos : ∀ n u v : Nat, u + v ≤ n → ab (N ⟨u, v⟩) = c → P ⟨u, v⟩ := by
  intro n
  induction n with
  | zero =>
    intro u v h hn
    have h := Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_le_zero h)
    rw [h.2] at hn ⊢
    exact base P c u hn h0
  | succ n ih =>
    intro u v h hn
    cases v with
    | zero => exact base P c u hn h0
    | succ j =>
    cases u with
    | zero =>
      have e : (⟨(0 : Nat), (j + 1 : Nat)⟩ : Zp) = ⟨(j + 1 : Nat), 0⟩ * ph := by
        generalize ((j + 1 : Nat) : Int) = V
        exact ext' (poly% [V] 0 = V * 0 + 0 * 1) (poly% [V] V = V * 1 + 0 * 0 + 0 * 1)
      rw [e] at hn ⊢
      apply h1
      apply base P c _ _ h0
      rw [N_mul, ab_mul] at hn
      rw [← hn]; exact (Nat.mul_one _).symm
    | succ i =>
      cases sn_cases (j + 1) (i + 1) with
      | inl h' =>
        obtain ⟨k, hk⟩ := h'
        rw [hk] at hn h ⊢
        have e : (⟨(i + 1 : Nat), (i + 1 + k : Nat)⟩ : Zp) = ⟨k, (i + 1 : Nat)⟩ * ph := by
          show (⟨(i + 1 : Nat), ((i + 1 : Nat) : Int) + k⟩ : Zp) = _
          generalize ((i + 1 : Nat) : Int) = U
          generalize (k : Int) = K
          exact ext' (poly% [U, K] U = K * 0 + U * 1) (poly% [U, K] U + K = K * 1 + U * 0 + U * 1)
        rw [e] at hn ⊢
        apply h1
        apply ih
        · have : (k + (i + 1)) + (i + 1) ≤ n + 1 := by
            rw [Nat.add_comm k, Nat.add_comm (i + 1 + k)]; exact h
          exact Nat.le_of_succ_le_succ
            (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le i)) _) this)
        · rw [N_mul, ab_mul] at hn
          rw [← hn]; exact (Nat.mul_one _).symm
      | inr h' =>
        obtain ⟨k, hk⟩ := h'
        exfalso
        rw [hk] at hn
        refine big (M := k * k + 2 * k + 3 * (j * k + j + k) + j * j + 2 * j) hc hn ?_
        show ((j : Int) + 1 + (k + 1)) * ((j : Int) + 1 + (k + 1))
          + ((j : Int) + 1 + (k + 1)) * ((j : Int) + 1) - ((j : Int) + 1) * ((j : Int) + 1)
          = (k : Int) * k + 2 * k + 3 * (j * k + j + k) + j * j + 2 * j + 5
        generalize (j : Int) = J
        generalize (k : Int) = K
        exact poly% [J, K] (J + 1 + (K + 1)) * (J + 1 + (K + 1)) + (J + 1 + (K + 1)) * (J + 1)
          - (J + 1) * (J + 1) = K * K + 2 * K + 3 * (J * K + J + K) + J * J + 2 * J + 5

include h1 h2 h3 h0 hc in
theorem desc_neg : ∀ n u v : Nat, u + v ≤ n → ab (N ⟨-(u : Int), v⟩) = c → P ⟨-(u : Int), v⟩ := by
  have b0 : ∀ u : Nat, ab (N ⟨-(u : Int), 0⟩) = c → P ⟨-(u : Int), 0⟩ := by
    intro u hn
    have e : (⟨-(u : Int), 0⟩ : Zp) = -⟨u, 0⟩ := rfl
    rw [e]
    apply h3
    apply base P c _ _ h0
    rw [← hn]
    apply congrArg
    show (u : Int) * u + u * 0 - 0 * 0 = -(u : Int) * -u + -u * 0 - 0 * 0
    generalize (u : Int) = U
    exact poly% [U] U * U + U * 0 - 0 * 0 = -U * -U + -U * 0 - 0 * 0
  intro n
  induction n with
  | zero =>
    intro u v h hn
    have h := Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_le_zero h)
    rw [h.2] at hn ⊢
    exact b0 u hn
  | succ n ih =>
    intro u v h hn
    cases v with
    | zero => exact b0 u hn
    | succ j =>
    cases u with
    | zero => exact desc_pos P h1 c hc h0 _ 0 (j + 1) (Nat.le_refl _) hn
    | succ i =>
      cases sn_cases (i + 1) (j + 1) with
      | inl h' =>
        obtain ⟨k, hk⟩ := h'
        rw [hk] at hn h ⊢
        have e : (⟨-((j + 1 + k : Nat) : Int), (j + 1 : Nat)⟩ : Zp)
            = -(⟨-((j + 1 : Nat) : Int), k⟩ * ps) := by
          show (⟨-(((j + 1 : Nat) : Int) + k), (j + 1 : Nat)⟩ : Zp) = _
          generalize ((j + 1 : Nat) : Int) = V
          generalize (k : Int) = K
          exact ext' (poly% [V, K] -(V + K) = -(-V * -1 + K * 1))
            (poly% [V, K] V = -(-V * 1 + K * -1 + K * 1))
        have hn' : ab (N ⟨-((j + 1 : Nat) : Int), k⟩) = c := by
          rw [← hn, ← ab_neg]
          apply congrArg
          show -N ⟨-((j + 1 : Nat) : Int), k⟩ = N ⟨-(((j + 1 : Nat) : Int) + k), (j + 1 : Nat)⟩
          generalize ((j + 1 : Nat) : Int) = V
          generalize (k : Int) = K
          exact poly% [V, K] -(-V * -V + -V * K - K * K)
            = -(V + K) * -(V + K) + -(V + K) * V - V * V
        rw [e]
        apply h3
        apply h2
        apply ih _ _ _ hn'
        exact Nat.le_of_succ_le_succ
          (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le j)) _) h)
      | inr h' =>
        obtain ⟨k, hk⟩ := h'
        exfalso
        rw [hk] at hn
        refine bign (M := k * k + 2 * k + 3 * (i * k + i + k) + i * i + 2 * i) hc hn ?_
        show -(-((i : Int) + 1) * -((i : Int) + 1) + -((i : Int) + 1) * ((i : Int) + 1 + (k + 1))
          - ((i : Int) + 1 + (k + 1)) * ((i : Int) + 1 + (k + 1)))
          = (k : Int) * k + 2 * k + 3 * (i * k + i + k) + i * i + 2 * i + 5
        generalize (i : Int) = J
        generalize (k : Int) = K
        exact poly% [J, K] -(-(J + 1) * -(J + 1) + -(J + 1) * (J + 1 + (K + 1))
          - (J + 1 + (K + 1)) * (J + 1 + (K + 1)))
          = K * K + 2 * K + 3 * (J * K + J + K) + J * J + 2 * J + 5

include h1 h2 h3 h0 hc in
theorem desc (x : Zp) (h : ab (N x) = c) : P x := by
  have nn : ∀ y : Zp, N (-y) = N y := fun ⟨a, b⟩ =>
    poly% [a, b] -a * -a + -a * -b - -b * -b = a * a + a * b - b * b
  obtain ⟨a, b⟩ := x
  obtain ⟨u, hu | hu⟩ := Int.eq_nat_or_neg a <;> obtain ⟨v, hv | hv⟩ := Int.eq_nat_or_neg b <;>
    rw [hu, hv] at h ⊢
  · exact desc_pos P h1 c hc h0 _ u v (Nat.le_refl _) h
  · have e : (⟨u, -(v : Int)⟩ : Zp) = -⟨-(u : Int), v⟩ := ext' (Int.neg_neg _).symm rfl
    rw [e] at h ⊢
    rw [nn] at h
    exact h3 _ (desc_neg P h1 h2 h3 c hc h0 _ u v (Nat.le_refl _) h)
  · exact desc_neg P h1 h2 h3 c hc h0 _ u v (Nat.le_refl _) h
  · have e : (⟨-(u : Int), -(v : Int)⟩ : Zp) = -⟨u, v⟩ := rfl
    rw [e] at h ⊢
    rw [nn] at h
    exact h3 _ (desc_pos P h1 c hc h0 _ u v (Nat.le_refl _) h)
end descent

theorem N_zero (x : Zp) (h : ab (N x) = 0) : x = 0 :=
  desc (fun x => x = 0) (fun x h => by rw [h]; rfl) (fun x h => by rw [h]; rfl)
    (fun x h => by rw [h]; rfl) 0 (Nat.zero_le 1)
    (fun u h => by
      have : u = 0 := (nmul_eq_zero h).elim id id
      rw [this]; rfl) x h

/-- fifth powers times `φᵏ`, `k < 5` -/
def S (x : Zp) : Prop := ∃ y : Zp, x = y ^. 5 ∨ x = ⟨0, 1⟩ * y ^. 5 ∨ x = ⟨1, 1⟩ * y ^. 5
  ∨ x = ⟨1, 2⟩ * y ^. 5 ∨ x = ⟨2, 3⟩ * y ^. 5

theorem sw {R : Type} [CR R] {p q f x : R} (h : p * f = q) : p * x * f = q * x := by
  rw [← h]; exact poly% [p, f, x] p * x * f = p * f * x
theorem mp5 {R : Type} [CR R] (x y : R) : (x * y) ^. 5 = x ^. 5 * y ^. 5 :=
  poly% [x, y] (x * y) ^. 5 = x ^. 5 * y ^. 5

theorem S_ph (x : Zp) (h : S x) : S (x * ph) := by
  obtain ⟨y, h | h | h | h | h⟩ := h <;> rw [h]
  · exact ⟨y, Or.inr (Or.inl (CR.mul_comm _ _))⟩
  · exact ⟨y, Or.inr (Or.inr (Or.inl (sw rfl)))⟩
  · exact ⟨y, Or.inr (Or.inr (Or.inr (Or.inl (sw rfl))))⟩
  · exact ⟨y, Or.inr (Or.inr (Or.inr (Or.inr (sw rfl))))⟩
  · exact ⟨ph * y, Or.inl (by rw [mp5]; exact sw rfl)⟩

theorem S_ps (x : Zp) (h : S x) : S (x * ps) := by
  obtain ⟨y, h | h | h | h | h⟩ := h <;> rw [h]
  · refine ⟨ps * y, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
    rw [mp5, ← CR.mul_assoc, CR.mul_comm]; rfl
  · exact ⟨y, Or.inl ((sw (q := 1) rfl).trans (CR.one_mul _))⟩
  · exact ⟨y, Or.inr (Or.inl (sw rfl))⟩
  · exact ⟨y, Or.inr (Or.inr (Or.inl (sw rfl)))⟩
  · exact ⟨y, Or.inr (Or.inr (Or.inr (Or.inl (sw rfl))))⟩

theorem n5 {R : Type} [CR R] (p x : R) : -(p * x ^. 5) = p * (-x) ^. 5 :=
  poly% [p, x] -(p * x ^. 5) = p * (-x) ^. 5

theorem S_neg (x : Zp) (h : S x) : S (-x) := by
  obtain ⟨y, h | h | h | h | h⟩ := h <;> rw [h]
  · exact ⟨-y, Or.inl (poly% [y] -(y ^. 5) = (-y) ^. 5)⟩
  · exact ⟨-y, Or.inr (Or.inl (n5 _ _))⟩
  · exact ⟨-y, Or.inr (Or.inr (Or.inl (n5 _ _)))⟩
  · exact ⟨-y, Or.inr (Or.inr (Or.inr (Or.inl (n5 _ _))))⟩
  · exact ⟨-y, Or.inr (Or.inr (Or.inr (Or.inr (n5 _ _))))⟩

theorem S_unit (x : Zp) (h : ab (N x) = 1) : S x :=
  desc S S_ph S_ps S_neg 1 (Nat.le_refl 1)
    (fun u h => ⟨1, Or.inl (by rw [nmul_eq_one h]; rfl)⟩) x h

theorem nadd_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c, Nat.mul_comm c]

/-! ### `ℤ[φ]` is norm-Euclidean -/

theorem N_small (r s : Int) (D : Nat) (hr : ab r + ab r ≤ D) (hs : ab s + ab s ≤ D) :
    ab (N ⟨r, s⟩) + ab (N ⟨r, s⟩) ≤ D * D := by
  have key : ∀ m : Nat, ab r ≤ m → ab s ≤ m → m + m ≤ D →
      ab (N ⟨r, s⟩) + ab (N ⟨r, s⟩) ≤ D * D := by
    intro m h1 h2 h3
    have a1 : ab (r * s) ≤ m * m := by rw [ab_mul]; exact Nat.mul_le_mul h1 h2
    have a2 : ab (r * r - s * s) ≤ m * m := by
      have e : r * r - s * s = sn (ab r * ab r) (ab s * ab s) := by
        have x1 := sn_pos 0 (ab r * ab r)
        have x2 := sn_pos 0 (ab s * ab s)
        rw [Nat.zero_add] at x1 x2
        have x3 : ((ab r * ab r : Nat) : Int) = r * r := Int.natAbs_mul_self
        have x4 : ((ab s * ab s : Nat) : Int) = s * s := Int.natAbs_mul_self
        rw [← x3, ← x4, Int.sub_eq_add_neg, ← x1, ← x2, sn_nneg, sn_add, Nat.zero_add]; rfl
      rw [e]
      exact sn_ab_le _ _ _ (Nat.mul_le_mul h1 h1) (Nat.mul_le_mul h2 h2)
    have e : N ⟨r, s⟩ = (r * r - s * s) + r * s :=
      poly% [r, s] r * r + r * s - s * s = (r * r - s * s) + r * s
    have a3 : ab (N ⟨r, s⟩) ≤ m * m + m * m := by
      rw [e]; exact Nat.le_trans (ab_add _ _) (Nat.add_le_add a2 a1)
    have a4 : (m + m) * (m + m) = (m * m + m * m) + (m * m + m * m) := by
      rw [Nat.mul_add, Nat.mul_comm (m + m) m, Nat.mul_add]
    have a5 := Nat.mul_le_mul h3 h3
    rw [a4] at a5
    exact Nat.le_trans (Nat.add_le_add a3 a3) a5
  cases Nat.le_total (ab r) (ab s) with
  | inl h => exact key _ h (Nat.le_refl _) hs
  | inr h => exact key _ (Nat.le_refl _) h hr

theorem bez_zp : Bez Zp := bez_of (fun x => ab (N x)) N_zero (fun x y hy => by
  have hy : ab (N y) ≠ 0 := hy
  obtain ⟨q1, r1, e1, h1⟩ := bdiv (N y) hy (x * cj y).a
  obtain ⟨q2, r2, e2, h2⟩ := bdiv (N y) hy (x * cj y).b
  refine ⟨⟨q1, q2⟩, x - ⟨q1, q2⟩ * y, ?_, ?_⟩
  · generalize (⟨q1, q2⟩ : Zp) = q
    exact poly% [x, y, q] x = q * y + (x - q * y)
  · have e : (x - ⟨q1, q2⟩ * y) * cj y = ⟨r1, r2⟩ := by
      have e3 : (x - ⟨q1, q2⟩ * y) * cj y = x * cj y - ⟨q1, q2⟩ * (y * cj y) := by
        generalize (⟨q1, q2⟩ : Zp) = q
        generalize cj y = z
        exact poly% [x, y, q, z] (x - q * y) * z = x * z - q * (y * z)
      rw [e3, mul_cj]
      show (⟨(x * cj y).a - (q1 * N y + q2 * 0),
        (x * cj y).b - (q1 * 0 + q2 * N y + q2 * 0)⟩ : Zp) = _
      rw [e1, e2]
      generalize N y = n
      exact ext' (poly% [q1, q2, r1, n] q1 * n + r1 - (q1 * n + q2 * 0) = r1)
        (poly% [q1, q2, r2, n] q2 * n + r2 - (q1 * 0 + q2 * n + q2 * 0) = r2)
    have hn := congrArg (fun z => ab (N z)) e
    have hn : ab (N ((x - ⟨q1, q2⟩ * y) * cj y)) = ab (N ⟨r1, r2⟩) := hn
    rw [N_mul, N_cj, ab_mul] at hn
    have hs := N_small r1 r2 _ h1 h2
    rw [← hn, ← nadd_mul] at hs
    exact lt_of_dbl (Nat.le_of_mul_le_mul_right hs (Nat.pos_of_ne_zero hy)) hy)

end Zp

/-! ## The descent -/
section main
open Zp

theorem five_ne : (5 : Int) ≠ 0 := by decide

theorem not_cop_five {w k : Int} (h : Cop w 5) (e : w ^. 5 = 5 * k) : False := by
  obtain ⟨u, v, h⟩ := (h.symm).pow5
  have : (5 : Int) * (u + v * k) = 1 := lc2 (c := 1) (c' := -v) h e (poly% [u, v, k, w]
    5 * (u + v * k) - 1 = 1 * (u * 5 + v * w ^. 5 - 1) + -v * (w ^. 5 - 5 * k))
  have h2 := ab_mul 5 (u + v * k)
  rw [this] at h2
  exact absurd (nmul_eq_one h2.symm) (by decide)

/-- `m + q φ` with `5 ∣ q`, norm a fifth power `w⁵`, `w` coprime to `5 q`: a fifth power. -/
theorem is_fifth {m k w : Int} (hN : N ⟨m, 5 * k⟩ = w ^. 5) (h : Cop w (5 * (5 * k)))
    (h5 : Cop w 5) : ∃ g : Zp, (⟨m, 5 * k⟩ : Zp) = g ^. 5 := by
  have hw : w ^. 5 ≠ 0 := by
    intro z
    exact not_cop_five h5 (k := 0) (z.trans (Int.mul_zero 5).symm)
  have hc : Cop (⟨m, 5 * k⟩ : Zp) (cj ⟨m, 5 * k⟩) := by
    obtain ⟨u, v, e⟩ := h.symm.pow5.symm
    rw [← hN] at e
    refine ⟨⟨u, 0⟩ * cj ⟨m, 5 * k⟩ + ⟨-v, 2 * v⟩, -⟨-v, 2 * v⟩, ?_⟩
    have e1 : (⟨u, 0⟩ * cj ⟨m, 5 * k⟩ + ⟨-v, 2 * v⟩) * (⟨m, 5 * k⟩ : Zp)
        + -⟨-v, 2 * v⟩ * cj ⟨m, 5 * k⟩ = ⟨u * N ⟨m, 5 * k⟩ + v * (5 * (5 * k)), 0⟩ := by
      exact ext' (poly% [u, v, m, k]
        (u * (m + 5 * k) + 0 * -(5 * k) + -v) * m
          + (u * -(5 * k) + 0 * (m + 5 * k) + 0 * -(5 * k) + 2 * v) * (5 * k)
          + (- -v * (m + 5 * k) + -(2 * v) * -(5 * k))
          = u * (m * m + m * (5 * k) - 5 * k * (5 * k)) + v * (5 * (5 * k)))
        (poly% [u, v, m, k]
        (u * (m + 5 * k) + 0 * -(5 * k) + -v) * (5 * k)
          + (u * -(5 * k) + 0 * (m + 5 * k) + 0 * -(5 * k) + 2 * v) * m
          + (u * -(5 * k) + 0 * (m + 5 * k) + 0 * -(5 * k) + 2 * v) * (5 * k)
          + (- -v * -(5 * k) + -(2 * v) * (m + 5 * k) + -(2 * v) * -(5 * k)) = 0)
    rw [e1, e]; rfl
  have hp : (⟨m, 5 * k⟩ : Zp) * cj ⟨m, 5 * k⟩ = (⟨w, 0⟩ : Zp) ^. 5 := by
    rw [mul_cj, hN, p5, p5]
    exact ext' (poly% [w] w * w * (w * w) * w
        = ((w * w + 0 * 0) * (w * w + 0 * 0)
          + (w * 0 + 0 * w + 0 * 0) * (w * 0 + 0 * w + 0 * 0)) * w
          + ((w * w + 0 * 0) * (w * 0 + 0 * w + 0 * 0)
          + (w * 0 + 0 * w + 0 * 0) * (w * w + 0 * 0)
          + (w * 0 + 0 * w + 0 * 0) * (w * 0 + 0 * w + 0 * 0)) * 0)
      (poly% [w] 0
        = ((w * w + 0 * 0) * (w * w + 0 * 0)
          + (w * 0 + 0 * w + 0 * 0) * (w * 0 + 0 * w + 0 * 0)) * 0
          + ((w * w + 0 * 0) * (w * 0 + 0 * w + 0 * 0)
          + (w * 0 + 0 * w + 0 * 0) * (w * w + 0 * 0)
          + (w * 0 + 0 * w + 0 * 0) * (w * 0 + 0 * w + 0 * 0)) * w
          + ((w * w + 0 * 0) * (w * 0 + 0 * w + 0 * 0)
          + (w * 0 + 0 * w + 0 * 0) * (w * w + 0 * 0)
          + (w * 0 + 0 * w + 0 * 0) * (w * 0 + 0 * w + 0 * 0)) * 0)
  obtain ⟨d, s, t, h1, h2⟩ := fifth bez_zp hc hp
  have n1 := congrArg N h1
  have n2 := congrArg N h2
  rw [N_mul] at n1 n2
  have hu : N s * N t = 1 := by
    have : w ^. 5 * (N s * N t) = w ^. 5 * 1 := by
      rw [← hN]
      generalize N (⟨m, 5 * k⟩ : Zp) = x at n1 n2 ⊢
      generalize N (d ^. 5) = y at n1 n2 ⊢
      generalize N s = a at n1 n2 ⊢
      generalize N t = b at n1 n2 ⊢
      exact lc2 (c := -1) (c' := -a) n1 n2 (poly% [x, y, a, b]
        x * (a * b) - x * 1 = -1 * (x - y * a) + -a * (y - x * b))
    exact icancel hw this
  have hs : ab (N s) = 1 := by
    have := ab_mul (N s) (N t)
    rw [hu] at this
    exact nmul_eq_one this.symm
  obtain ⟨y, hy⟩ := S_unit s hs
  -- the exponent of φ must vanish modulo 5
  have key : ∀ p q : Int, (∀ A D : Int, ∃ c z : Int,
      c * (A * q + 5 * D * p + 5 * D * q) = A + 5 * z) →
      s = ⟨p, q⟩ * y ^. 5 → False := by
    intro p q hpq e
    have e2 : (⟨m, 5 * k⟩ : Zp) = (d * y) ^. 5 * ⟨p, q⟩ := by
      rw [h1, e, mp5]
      generalize (⟨p, q⟩ : Zp) = r
      exact poly% [d, y, r] d ^. 5 * (r * y ^. 5) = d ^. 5 * y ^. 5 * r
    cases hg : d * y with
    | mk a b =>
    rw [hg] at e2
    have hb := p5_b a b
    generalize T (N ⟨a, b⟩) b = Q at hb
    cases hz : (⟨a, b⟩ : Zp) ^. 5 with
    | mk A B =>
    rw [hz] at e2 hb
    have hb : B = 5 * (b * Q) := hb.trans (imul_assoc 5 b Q)
    generalize b * Q = D at hb
    rw [hb] at e2
    have hk : 5 * k = A * q + 5 * D * p + 5 * D * q := congrArg Zp.b e2
    obtain ⟨c, z, hcz⟩ := hpq A D
    rw [← hk] at hcz
    have hn := hN
    rw [e2, N_mul] at hn
    refine not_cop_five h5 (w := w) (k := ((c * k - z) * (A + 5 * D) - 5 * D * D) * N ⟨p, q⟩) ?_
    rw [← hn]
    show (A * A + A * (5 * D) - 5 * D * (5 * D)) * N ⟨p, q⟩ = _
    generalize N ⟨p, q⟩ = M
    exact lc1 (c := -(A + 5 * D) * M) hcz
      (poly% [A, D, M, c, k, z]
        (A * A + A * (5 * D) - 5 * D * (5 * D)) * M
          - 5 * (((c * k - z) * (A + 5 * D) - 5 * D * D) * M)
        = -(A + 5 * D) * M * (c * (5 * k) - (A + 5 * z)))
  rcases hy with e | e | e | e | e
  · exact ⟨d * y, by rw [h1, e, mp5]⟩
  · exact (key 0 1 (fun A D => ⟨1, D, poly% [A, D]
      1 * (A * 1 + 5 * D * 0 + 5 * D * 1) = A + 5 * D⟩) e).elim
  · exact (key 1 1 (fun A D => ⟨1, 2 * D, poly% [A, D]
      1 * (A * 1 + 5 * D * 1 + 5 * D * 1) = A + 5 * (2 * D)⟩) e).elim
  · exact (key 1 2 (fun A D => ⟨3, A + 9 * D, poly% [A, D]
      3 * (A * 2 + 5 * D * 1 + 5 * D * 2) = A + 5 * (A + 9 * D)⟩) e).elim
  · exact (key 2 3 (fun A D => ⟨2, A + 10 * D, poly% [A, D]
      2 * (A * 3 + 5 * D * 2 + 5 * D * 3) = A + 5 * (A + 10 * D)⟩) e).elim

theorem pw5_zero : (0 : Int) ^. 5 = 0 := rfl

theorem pw5_ne {x : Int} (h : x ≠ 0) : x ^. 5 ≠ 0 := by
  intro e
  rw [p5] at e
  exact h ((imul_eq_zero e).elim (fun e => (imul_eq_zero e).elim
    (fun e => (imul_eq_zero e).elim id id) (fun e => (imul_eq_zero e).elim id id)) id)

theorem of_pw5_ne {x : Int} (h : x ^. 5 ≠ 0) : x ≠ 0 := by
  intro e; rw [e] at h; exact h pw5_zero

/-- natural fifth power -/
abbrev n5p (n : Nat) : Nat := (n * n) * (n * n) * n

theorem ab_pw5 (x : Int) : ab (x ^. 5) = n5p (ab x) := by
  rw [p5, ab_mul, ab_mul, ab_mul]

theorem n5p_mono {a b : Nat} (h : a ≤ b) : n5p a ≤ n5p b :=
  have h2 := Nat.mul_le_mul h h
  Nat.mul_le_mul (Nat.mul_le_mul h2 h2) h

/-- size estimate: `z` = |c|⁵, `X⁵ = z |T|`, `16 |T| ≥ 5 |5 z|⁴` gives `c² < X`. -/
theorem size {c C b w A : Int} (hb : b = 5 * c ^. 5) (hC : c ^. 5 * T w b = C ^. 5)
    (hA : 4 * w + 5 * (b * b) = A * A) (hc : c ≠ 0) : ab (c * c) < ab C := by
  cases Nat.lt_or_ge (ab (c * c)) (ab C) with
  | inl h => exact h
  | inr h =>
    exfalso
    have h5 := n5p_mono h
    rw [← ab_pw5, ← ab_pw5, ← hC, ab_mul] at h5
    have e1 : (c * c) ^. 5 = c ^. 5 * c ^. 5 := mp5 c c
    rw [e1, ab_mul] at h5
    have hz : 0 < ab (c ^. 5) := by
      cases Nat.eq_zero_or_pos (ab (c ^. 5)) with
      | inl z => exact absurd (ab_zero z) (pw5_ne hc)
      | inr p => exact p
    have hT := Nat.le_of_mul_le_mul_left h5 hz
    -- 16 T = 5 b⁴ + (nonnegative)
    have e2 : 16 * T w b = 5 * ((b * b) * (b * b))
      + ((A * A) * (A * A) + 10 * ((A * A) * (b * b))) := by
      rw [← hA]
      exact poly% [w, b] 16 * (w * w + 5 * w * (b * b) + 5 * (b * b) * (b * b))
        = 5 * ((b * b) * (b * b)) + ((4 * w + 5 * (b * b)) * (4 * w + 5 * (b * b))
          + 10 * ((4 * w + 5 * (b * b)) * (b * b)))
    have sqn : ∀ x : Int, x * x = ((ab x * ab x : Nat) : Int) := fun x => Int.natAbs_mul_self.symm
    rw [sqn A, sqn b] at e2
    have e3 := congrArg ab e2
    rw [ab_mul] at e3
    have e3 : 16 * ab (T w b) = 5 * ((ab b * ab b) * (ab b * ab b))
      + ((ab A * ab A) * (ab A * ab A) + 10 * ((ab A * ab A) * (ab b * ab b))) := e3
    have e4 : 5 * ((ab b * ab b) * (ab b * ab b)) ≤ 16 * ab (T w b) := by
      rw [e3]; exact Nat.le_add_right _ _
    have e5 : ab b = 5 * ab (c ^. 5) := by rw [hb, ab_mul]; rfl
    rw [e5] at e4
    generalize ab (c ^. 5) = z at *
    generalize ab (T w b) = Y at *
    -- 5 (5z)⁴ ≤ 16 Y ≤ 16 z
    have e6 := Nat.le_trans e4 (Nat.mul_le_mul_left 16 hT)
    have g1 : 5 * z * 1 ≤ 5 * z * (5 * z) := Nat.mul_le_mul_left _ (Nat.mul_pos (by decide) hz)
    rw [Nat.mul_one] at g1
    have g2 : 5 * z * 1 ≤ 5 * z * (5 * z) * (5 * z * (5 * z)) :=
      Nat.mul_le_mul g1 (Nat.mul_pos (Nat.mul_pos (by decide) hz) (Nat.mul_pos (by decide) hz))
    rw [Nat.mul_one] at g2
    have g3 := Nat.le_trans (Nat.mul_le_mul_left 5 g2) e6
    rw [← nmul_assoc] at g3
    exact absurd (Nat.le_of_mul_le_mul_right g3 hz) (by decide)

theorem descent : ∀ n : Nat, ∀ m C w : Int, ab C ≤ n → C ≠ 0 →
    N ⟨m, 5 * (5 * C ^. 5)⟩ = w ^. 5 → Cop w 5 → Cop w C → False := by
  intro n
  induction n with
  | zero => intro m C w h h0; exact absurd (ab_zero (Nat.eq_zero_of_le_zero h)) h0
  | succ n ih =>
    intro m C w hn h0 hN h5 hC
    have hC5 := hC.pow5
    obtain ⟨⟨a, b⟩, hg⟩ := is_fifth hN (h5.mul (h5.mul (h5.mul hC5))) h5
    have hb := congrArg Zp.b hg
    rw [p5_b] at hb
    have hn' := congrArg N hg
    rw [N_p5, hN] at hn'
    have hA : 4 * N ⟨a, b⟩ + 5 * (b * b) = (2 * a + b) * (2 * a + b) :=
      poly% [a, b] 4 * (a * a + a * b - b * b) + 5 * (b * b) = (2 * a + b) * (2 * a + b)
    generalize N ⟨a, b⟩ = v at hb hn' hA
    -- b * T = 5 C⁵
    have hb : b * T v b = 5 * C ^. 5 := by
      apply icancel five_ne
      rw [← imul_assoc]; exact hb.symm
    have cop : ∀ x : Int, Cop w x → Cop v x := by
      intro x hx
      have := hx.symm.pow5
      rw [hn'] at this
      exact this.of_pow5.symm
    have v5 := cop 5 h5
    have vb : Cop v b := (cop (b * T v b) (by rw [hb]; exact h5.mul hC5)).of_mul
    have v5b := v5.mul vb
    have T5b : Cop (5 * b) (T v b) := by
      have h := (v5b.symm.mul v5b.symm).shift (b * (v + b * b))
      have e : T v b = v * v + 5 * b * (b * (v + b * b)) := poly% [v, b]
        v * v + 5 * v * (b * b) + 5 * (b * b) * (b * b) = v * v + 5 * b * (b * (v + b * b))
      rw [e]; exact h
    have T5 : Cop (5 : Int) (T v b) := T5b.symm.of_mul.symm
    obtain ⟨b', hb'⟩ := gauss T5 hb
    have hbT : b' * T v b = C ^. 5 := by
      apply icancel five_ne
      rw [← hb, ← imul_assoc, ← hb']
    have b'T : Cop b' (T v b) := by
      have h := T5b.symm
      have e : 5 * b = b' * 25 := by rw [hb']; exact poly% [b'] 5 * (5 * b') = b' * 25
      rw [e] at h; exact h.of_mul.symm
    have hCne := pw5_ne h0
    have b'0 : b' ≠ 0 := by
      intro z; apply hCne; rw [← hbT, z]; exact zero_mul' _
    have T0 : T v b ≠ 0 := by
      intro z; apply hCne; rw [← hbT, z]; exact Int.mul_zero _
    obtain ⟨c, hc⟩ := int_fifth b'0 b'T hbT
    obtain ⟨t, ht⟩ := int_fifth T0 b'T.symm ((imul_comm _ _).trans hbT)
    rw [hc] at hb' hbT b'0
    have c0 := of_pw5_ne b'0
    have hlt := size hb' hbT hA c0
    have tcop : Cop t (5 * b) := by
      have h := T5b; rw [ht] at h; exact h.of_pow5.symm
    have t5 : Cop t 5 := tcop.of_mul
    have tc : Cop t c := by
      have e : 5 * b = c ^. 5 * 25 := by
        rw [hb']; generalize c ^. 5 = x; exact poly% [x] 5 * (5 * x) = x * 25
      rw [e] at tcop; exact tcop.of_mul.of_pow5
    refine ih (v + 2 * (b * b)) (c * c) t (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hn)) ?_ ?_ t5
      (tc.mul tc)
    · intro z; exact c0 ((imul_eq_zero z).elim id id)
    · have e : 5 * (5 * (c * c) ^. 5) = b * b := by
        rw [hb', mp5]; generalize c ^. 5 = x
        exact poly% [x] 5 * (5 * (x * x)) = 5 * x * (5 * x)
      rw [e, ← ht]
      exact poly% [v, b] (v + 2 * (b * b)) * (v + 2 * (b * b)) + (v + 2 * (b * b)) * (b * b)
          - b * b * (b * b) = v * v + 5 * v * (b * b) + 5 * (b * b) * (b * b)

/-! ## From the Fermat equation to the descent -/

theorem mod5 (x : Int) : ∃ k, x = 5 * k ∨ x = 5 * k + 1 ∨ x = 5 * k - 1 ∨ x = 5 * k + 2
    ∨ x = 5 * k - 2 := by
  obtain ⟨q, r, e, h⟩ := bdiv 5 (by decide) x
  have h : ab r + ab r ≤ 5 := h
  refine ⟨q, ?_⟩
  have h2 : ab r ≤ 2 := by
    cases Nat.lt_or_ge 2 (ab r) with
    | inl l => exact absurd (Nat.le_trans (Nat.add_le_add l l) h) (by decide)
    | inr l => exact l
  have e' : x = 5 * q + r := by rw [e, imul_comm]
  have : r = 0 ∨ (r = 1 ∨ r = -1) ∨ (r = 2 ∨ r = -2) := by
    cases Nat.lt_or_eq_of_le h2 with
    | inr h => right; right
               cases Int.natAbs_eq r with
               | inl e => left; rw [e]; rw [show r.natAbs = 2 from h]; rfl
               | inr e => right; rw [e]; rw [show r.natAbs = 2 from h]; rfl
    | inl h => cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
      | inr h => right; left; exact ab_one h
      | inl h => left; exact ab_zero (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h))
  rcases this with h | (h | h) | (h | h) <;> rw [h] at e'
  · left; rw [e']; exact Int.add_zero _
  · right; left; exact e'
  · right; right; left; exact e'
  · right; right; right; left; exact e'
  · right; right; right; right; exact e'

theorem fermat5 (x : Int) : ∃ k, x ^. 5 = x + 5 * k := by
  obtain ⟨k, h | h | h | h | h⟩ := mod5 x <;> rw [h]
  · exact ⟨625 * k ^. 5 - k, poly% [k] (5 * k) ^. 5 = 5 * k + 5 * (625 * k ^. 5 - k)⟩
  · exact ⟨625 * k ^. 5 + 625 * k ^. 4 + 250 * k ^. 3 + 50 * k ^. 2 + 4 * k, poly% [k]
      (5 * k + 1) ^. 5 = 5 * k + 1
        + 5 * (625 * k ^. 5 + 625 * k ^. 4 + 250 * k ^. 3 + 50 * k ^. 2 + 4 * k)⟩
  · exact ⟨625 * k ^. 5 - 625 * k ^. 4 + 250 * k ^. 3 - 50 * k ^. 2 + 4 * k, poly% [k]
      (5 * k - 1) ^. 5 = 5 * k - 1
        + 5 * (625 * k ^. 5 - 625 * k ^. 4 + 250 * k ^. 3 - 50 * k ^. 2 + 4 * k)⟩
  · exact ⟨625 * k ^. 5 + 1250 * k ^. 4 + 1000 * k ^. 3 + 400 * k ^. 2 + 79 * k + 6, poly% [k]
      (5 * k + 2) ^. 5 = 5 * k + 2
        + 5 * (625 * k ^. 5 + 1250 * k ^. 4 + 1000 * k ^. 3 + 400 * k ^. 2 + 79 * k + 6)⟩
  · exact ⟨625 * k ^. 5 - 1250 * k ^. 4 + 1000 * k ^. 3 - 400 * k ^. 2 + 79 * k - 6, poly% [k]
      (5 * k - 2) ^. 5 = 5 * k - 2
        + 5 * (625 * k ^. 5 - 1250 * k ^. 4 + 1000 * k ^. 3 - 400 * k ^. 2 + 79 * k - 6)⟩

/-- fifth powers modulo 25 -/
theorem mod25 (x : Int) : (∃ k, x = 5 * k) ∨ ∃ k, x ^. 5 = 25 * k + 1 ∨ x ^. 5 = 25 * k + -1
    ∨ x ^. 5 = 25 * k + 7 ∨ x ^. 5 = 25 * k + -7 := by
  obtain ⟨k, h | h | h | h | h⟩ := mod5 x
  · exact Or.inl ⟨k, h⟩
  · exact Or.inr ⟨125 * k ^. 5 + 125 * k ^. 4 + 50 * k ^. 3 + 10 * k ^. 2 + k, Or.inl (by
      rw [h]; exact poly% [k] (5 * k + 1) ^. 5
        = 25 * (125 * k ^. 5 + 125 * k ^. 4 + 50 * k ^. 3 + 10 * k ^. 2 + k) + 1)⟩
  · exact Or.inr ⟨125 * k ^. 5 - 125 * k ^. 4 + 50 * k ^. 3 - 10 * k ^. 2 + k, Or.inr (Or.inl (by
      rw [h]; exact poly% [k] (5 * k - 1) ^. 5
        = 25 * (125 * k ^. 5 - 125 * k ^. 4 + 50 * k ^. 3 - 10 * k ^. 2 + k) + -1))⟩
  · exact Or.inr ⟨125 * k ^. 5 + 250 * k ^. 4 + 200 * k ^. 3 + 80 * k ^. 2 + 16 * k + 1,
      Or.inr (Or.inr (Or.inl (by
      rw [h]; exact poly% [k] (5 * k + 2) ^. 5
        = 25 * (125 * k ^. 5 + 250 * k ^. 4 + 200 * k ^. 3 + 80 * k ^. 2 + 16 * k + 1) + 7)))⟩
  · exact Or.inr ⟨125 * k ^. 5 - 250 * k ^. 4 + 200 * k ^. 3 - 80 * k ^. 2 + 16 * k - 1,
      Or.inr (Or.inr (Or.inr (by
      rw [h]; exact poly% [k] (5 * k - 2) ^. 5
        = 25 * (125 * k ^. 5 - 250 * k ^. 4 + 200 * k ^. 3 - 80 * k ^. 2 + 16 * k - 1) + -7)))⟩

theorem small25 {k n : Int} (h : 25 * k = n) (hn : ab n < 25) : n = 0 := by
  have h1 := ab_mul 25 k
  rw [h] at h1
  cases Nat.eq_zero_or_pos (ab k) with
  | inl z => rw [z] at h1; exact ab_zero h1
  | inr p => rw [h1] at hn
             exact absurd hn (Nat.not_lt_of_le (Nat.mul_le_mul_left 25 p))

/-- one of the three numbers is divisible by 5 -/
theorem five_dvd {x y z : Int} (h : x ^. 5 + y ^. 5 = z ^. 5) :
    (∃ k, x = 5 * k) ∨ (∃ k, y = 5 * k) ∨ (∃ k, z = 5 * k) := by
  cases mod25 x with
  | inl h => exact Or.inl h
  | inr hx =>
  cases mod25 y with
  | inl h => exact Or.inr (Or.inl h)
  | inr hy =>
  cases mod25 z with
  | inl h => exact Or.inr (Or.inr h)
  | inr hz =>
  exfalso
  obtain ⟨i, hx⟩ := hx
  obtain ⟨j, hy⟩ := hy
  obtain ⟨k, hz⟩ := hz
  have fin : ∀ p q r : Int, x ^. 5 = 25 * i + p → y ^. 5 = 25 * j + q → z ^. 5 = 25 * k + r →
      25 * (k - i - j) = p + q - r := by
    intro p q r h1 h2 h3
    rw [h1, h2, h3] at h
    exact lc1 (c := -1) h (poly% [i, j, k, p, q, r] 25 * (k - i - j) - (p + q - r)
      = -1 * (25 * i + p + (25 * j + q) - (25 * k + r)))
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
    rcases hz with hz | hz | hz | hz <;>
    exact absurd (small25 (fin _ _ _ hx hy hz) (by decide)) (by decide)

/-- The case `5 ∣ z`, `x, y` coprime. -/
theorem case5 {x y z : Int} (hz : z ≠ 0) (hc : Cop x y)
    (h : x ^. 5 + y ^. 5 = (5 * z) ^. 5) : False := by
  have hs : ∃ r, x + y = 5 * r := by
    obtain ⟨i, hi⟩ := fermat5 x
    obtain ⟨j, hj⟩ := fermat5 y
    rw [hi, hj] at h
    have e : (5 * z) ^. 5 = 5 * (625 * z ^. 5) :=
      poly% [z] (5 * z) ^. 5 = 5 * (625 * z ^. 5)
    rw [e] at h
    generalize 625 * z ^. 5 = w at h
    exact ⟨w - i - j, lc1 (c := 1) h (poly% [x, y, w, i, j]
      x + y - 5 * (w - i - j) = 1 * (x + 5 * i + (y + 5 * j) - 5 * w))⟩
  obtain ⟨r, hr⟩ := hs
  -- coprimality of x + y and x y
  have c1 : Cop (x * y) (5 * r) := by
    rw [← hr]
    have a1 : Cop x (x + y) := by
      have := hc.shift 1
      rw [mul_one', iadd_comm] at this; exact this
    have a2 : Cop y (x + y) := by
      have := hc.symm.shift 1
      rw [mul_one'] at this; exact this
    exact (a1.symm.mul a2.symm).symm
  generalize ht : x * y * (x * y) + 5 * r * (-5 * (r * (x * y)) + 25 * (r * r * r)) = t
  have ct : Cop (5 * r) t := by
    rw [← ht]; exact (c1.symm.mul c1.symm).shift _
  have t5 : Cop t 5 := ct.symm.of_mul
  have tr : Cop t r := by
    have := ct.symm; rw [imul_comm 5 r] at this; exact this.of_mul
  -- 125 z⁵ = r t
  have e1 : r * t = 125 * z ^. 5 := by
    apply icancel (k := 25) (by decide)
    have e : (5 * z) ^. 5 = 3125 * z ^. 5 := poly% [z] (5 * z) ^. 5 = 3125 * z ^. 5
    rw [e] at h
    rw [← ht]
    generalize z ^. 5 = w at h ⊢
    exact lc2 (c := 1)
      (c' := -((x + y)*(x + y)*(x + y)*(x + y) + (x + y)*(x + y)*(x + y)*(5 * r)
        + (x + y)*(x + y)*(5 * r)*(5 * r) + (x + y)*(5 * r)*(5 * r)*(5 * r)
        + (5 * r)*(5 * r)*(5 * r)*(5 * r)
        - 5*(x * y)*((x + y)*(x + y) + (x + y)*(5 * r) + (5 * r)*(5 * r)) + 5*(x * y)*(x * y)))
      h hr (poly% [x, y, r, w]
      25 * (r * (x * y * (x * y) + 5 * r * (-5 * (r * (x * y)) + 25 * (r * r * r))))
        - 25 * (125 * w)
        = 1 * (x ^. 5 + y ^. 5 - 3125 * w)
          + -((x + y)*(x + y)*(x + y)*(x + y) + (x + y)*(x + y)*(x + y)*(5 * r)
            + (x + y)*(x + y)*(5 * r)*(5 * r) + (x + y)*(5 * r)*(5 * r)*(5 * r)
            + (5 * r)*(5 * r)*(5 * r)*(5 * r)
            - 5*(x * y)*((x + y)*(x + y) + (x + y)*(5 * r) + (5 * r)*(5 * r)) + 5*(x * y)*(x * y))
            * (x + y - 5 * r))
  have t125 : Cop (125 : Int) t := by
    have := (t5.mul (t5.mul t5)).symm; exact this
  obtain ⟨s, hs⟩ := gauss t125 e1
  have e2 : s * t = z ^. 5 := by
    apply icancel (k := 125) (by decide)
    rw [← e1, hs, imul_assoc]
  have ts : Cop t s := by
    rw [hs, imul_comm] at tr; exact tr.of_mul
  have z5 := pw5_ne hz
  have s0 : s ≠ 0 := by intro q; apply z5; rw [← e2, q]; exact zero_mul' _
  have t0 : t ≠ 0 := by intro q; apply z5; rw [← e2, q]; exact Int.mul_zero _
  obtain ⟨u, hu⟩ := int_fifth s0 ts.symm e2
  obtain ⟨w, hw⟩ := int_fifth t0 ts ((imul_comm _ _).trans e2)
  have w5 : Cop w 5 := by rw [hw] at t5; exact t5.symm.of_pow5.symm
  have wu : Cop w u := by rw [hw, hu] at ts; exact (ts.of_pow5).symm.of_pow5.symm
  have u0 : u ≠ 0 := by rw [hu] at s0; exact of_pw5_ne s0
  refine descent _ (10 * (r * r) - x * y) (5 * (u * u)) w (Nat.le_refl _) ?_ ?_ w5
    (w5.mul (wu.mul wu))
  · intro q
    exact (imul_eq_zero q).elim five_ne (fun q => u0 ((imul_eq_zero q).elim id id))
  · have e : 5 * (5 * (5 * (u * u)) ^. 5) = 5 * (r * r) := by
      rw [hs, hu, mp5, mp5]; generalize u ^. 5 = v
      exact poly% [v] 5 * (5 * (5 ^. 5 * (v * v))) = 5 * (125 * v * (125 * v))
    rw [e, ← hw, ← ht]
    generalize x * y = P
    exact poly% [P, r] (10 * (r * r) - P) * (10 * (r * r) - P) + (10 * (r * r) - P) * (5 * (r * r))
      - 5 * (r * r) * (5 * (r * r)) = P * P + 5 * r * (-5 * (r * P) + 25 * (r * r * r))

theorem coprime_case {x y z : Int} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hc : Cop x y)
    (h : x ^. 5 + y ^. 5 = z ^. 5) : False := by
  have h5 : ∀ k : Int, 5 * k ≠ 0 → k ≠ 0 := by
    intro k hk e; apply hk; rw [e]; rfl
  have flip : ∀ {x y : Int}, Cop x y → x ^. 5 + y ^. 5 = z ^. 5 → Cop z (-y) := by
    intro x y hc h
    obtain ⟨u, v, e⟩ := hc.symm.pow5.symm
    exact ⟨u * z ^. 4, u * y ^. 4 - v, lc2 (c := 1) (c' := -u) e h (poly% [x, y, z, u, v]
      u * z ^. 4 * z + (u * y ^. 4 - v) * -y - 1
        = 1 * (u * x ^. 5 + v * y - 1) + -u * (x ^. 5 + y ^. 5 - z ^. 5))⟩
  rcases five_dvd h with ⟨k, e⟩ | ⟨k, e⟩ | ⟨k, e⟩
  · refine case5 (x := z) (y := -y) (z := k) (h5 k (by rw [← e]; exact hx)) (flip hc h) ?_
    rw [← e]
    exact lc1 (c := -1) h (poly% [x, y, z]
      z ^. 5 + (-y) ^. 5 - x ^. 5 = -1 * (x ^. 5 + y ^. 5 - z ^. 5))
  · refine case5 (x := z) (y := -x) (z := k) (h5 k (by rw [← e]; exact hy))
      (flip hc.symm ((iadd_comm _ _).trans h)) ?_
    rw [← e]
    exact lc1 (c := -1) h (poly% [x, y, z]
      z ^. 5 + (-x) ^. 5 - y ^. 5 = -1 * (x ^. 5 + y ^. 5 - z ^. 5))
  · rw [e] at h hz
    exact case5 (h5 k hz) hc h

/-- if `d = u a + v b`, `a = d p`, `b = d q`, `d ≠ 0`, then `p, q` are coprime -/
theorem cop_quot {d u v a b p q : Int} (hd : d ≠ 0) (h : d = u * a + v * b) (ha : a = d * p)
    (hb : b = d * q) : Cop p q := by
  refine ⟨u, v, icancel hd ?_⟩
  exact lc3 (c := -1) (c' := -u) (c'' := -v) h ha hb (poly% [d, u, v, a, b, p, q]
    d * (u * p + v * q) - d * 1 = -1 * (d - (u * a + v * b)) + -u * (a - d * p) + -v * (b - d * q))

theorem dvd_of_pw5 {d z n : Int} (hd : d ≠ 0) (h : d ^. 5 * n = z ^. 5) : ∃ k, z = d * k := by
  obtain ⟨g, u, v, p, q, h1, h2, h3⟩ := bez_int d z
  have g0 : g ≠ 0 := by intro e; apply hd; rw [h2, e]; exact zero_mul' _
  have hc := cop_quot g0 h1 h2 h3
  have e : p ^. 5 * n = q ^. 5 := by
    apply icancel (pw5_ne g0)
    rw [h2, h3, mp5, mp5, imul_assoc] at h; exact h
  obtain ⟨s, t, hst⟩ := hc.pow5
  have hu : p * (s + t * (p ^. 4 * n)) = 1 := lc2 (c := 1) (c' := t) hst e
    (poly% [p, q, n, s, t] p * (s + t * (p ^. 4 * n)) - 1
      = 1 * (s * p + t * q ^. 5 - 1) + t * (p ^. 5 * n - q ^. 5))
  generalize s + t * (p ^. 4 * n) = m at hu
  refine ⟨m * q, ?_⟩
  exact lc3 (c := 1) (c' := -(m * q)) (c'' := -(g * q)) h3 h2 hu (poly% [z, d, g, m, p, q]
    z - d * (m * q) = 1 * (z - g * q) + -(m * q) * (d - g * p) + -(g * q) * (p * m - 1))

theorem flt5_int {x y z : Int} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : x ^. 5 + y ^. 5 = z ^. 5) : False := by
  obtain ⟨d, u, v, p, q, h1, h2, h3⟩ := bez_int x y
  have ne : ∀ {a k : Int}, a = d * k → a ≠ 0 → k ≠ 0 := by
    intro a k e ha hk; apply ha; rw [e, hk]; exact Int.mul_zero _
  have d0 : d ≠ 0 := by intro e; apply hx; rw [h2, e]; exact zero_mul' _
  have hc := cop_quot d0 h1 h2 h3
  have e : d ^. 5 * (p ^. 5 + q ^. 5) = z ^. 5 := by
    rw [← h, h2, h3, mp5, mp5, imul_add]
  obtain ⟨r, hr⟩ := dvd_of_pw5 d0 e
  refine coprime_case (ne h2 hx) (ne h3 hy) (ne hr hz) hc (icancel (pw5_ne d0) ?_)
  rw [e, hr, mp5]

end main

end FLT5

/-- Fermat's Last Theorem for exponent 5. -/
theorem fermats_last_theorem_n_5 (a b c : Nat) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) : a ^ 5 + b ^ 5 ≠ c ^ 5 := by
  intro h
  have ne : ∀ n : Nat, 0 < n → (n : Int) ≠ 0 := fun n hn e =>
    absurd hn (by rw [Int.ofNat_eq_zero.mp e]; exact Nat.lt_irrefl 0)
  have cast : ∀ n : Nat, ((n ^ 5 : Nat) : Int) = FLT5.pw (n : Int) 5 := fun _ => rfl
  refine FLT5.flt5_int (ne a ha) (ne b hb) (ne c hc) ?_
  have h2 : ((a ^ 5 + b ^ 5 : Nat) : Int) = ((c ^ 5 : Nat) : Int) := congrArg _ h
  exact h2

/-- info: 'fermats_last_theorem_n_5' does not depend on any axioms -/
#guard_msgs in
#print axioms fermats_last_theorem_n_5
