namespace FLT3

/-! ### Two `Nat` facts whose core versions use `propext` -/

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]
theorem nat_mul_assoc (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl
  | c+1 => by rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, nat_mul_assoc a b c]

/-! ### Integers as differences of naturals (core's `Int` lemmas use `propext`) -/

abbrev D (m n : Nat) : Int := Int.subNatNat m n

theorem D_zero (m : Nat) : D m 0 = Int.ofNat m := by
  show Int.subNatNat m 0 = _
  unfold Int.subNatNat
  rw [Nat.zero_sub]; rfl

theorem D_succ (m n : Nat) : D (m+1) (n+1) = D m n := by
  show Int.subNatNat _ _ = Int.subNatNat _ _
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem D_shift (m n k : Nat) : D (m+k) (n+k) = D m n := by
  induction k with
  | zero => rfl
  | succ k ih => exact (D_succ (m+k) (n+k)).trans ih

theorem D_eq {m n p q : Nat} (h : m + q = p + n) : D m n = D p q := by
  rw [← D_shift m n q, h, Nat.add_comm n q, D_shift]

theorem D_ind {P : Nat → Nat → Prop} (h0 : ∀ a, P a 0) (h1 : ∀ b, P 0 (b+1))
    (hs : ∀ a b, P a b → P (a+1) (b+1)) : ∀ a b, P a b
  | a, 0 => h0 a
  | 0, b+1 => h1 b
  | a+1, b+1 => hs a b (D_ind h0 h1 hs a b)

theorem D_rep (x : Int) : ∃ m n, x = D m n := by
  cases x with
  | ofNat m => exact ⟨m, 0, (D_zero m).symm⟩
  | negSucc n => exact ⟨0, n+1, rfl⟩

theorem D_neg (a b : Nat) : -(D a b) = D b a := by
  refine D_ind (P := fun a b => -(D a b) = D b a) ?_ ?_ ?_ a b
  · intro a; rw [D_zero]; cases a <;> rfl
  · intro b; rw [D_zero]; rfl
  · intro a b h; rw [D_succ, D_succ]; exact h

theorem D_add (a b c d : Nat) : D a b + D c d = D (a+c) (b+d) := by
  refine D_ind (P := fun a b => D a b + D c d = D (a+c) (b+d)) ?_ ?_ ?_ a b
  · intro a
    refine D_ind (P := fun c d => D a 0 + D c d = D (a+c) (0+d)) ?_ ?_ ?_ c d
    · intro c; rw [D_zero, D_zero, D_zero]; rfl
    · intro d; rw [D_zero, Nat.zero_add]; rfl
    · intro c d h
      rw [D_succ, h]; exact (D_succ (a+c) (0+d)).symm
  · intro b
    refine D_ind (P := fun c d => D 0 (b+1) + D c d = D (0+c) (b+1+d)) ?_ ?_ ?_ c d
    · intro c; rw [D_zero, Nat.zero_add]; rfl
    · intro d
      rw [show b+1+(d+1) = (b+d+1)+1 from by rw [Nat.add_right_comm b 1 (d+1)]; rfl]; rfl
    · intro c d h
      rw [D_succ, h]; exact (D_succ (0+c) (b+1+d)).symm
  · intro a b h
    rw [D_succ, h, Nat.add_right_comm a 1 c, Nat.add_right_comm b 1 d, D_succ]

theorem nat_swap (a b c d : Nat) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm b c d]

theorem D_mul (a b c d : Nat) : D a b * D c d = D (a*c+b*d) (a*d+b*c) := by
  refine D_ind (P := fun a b => D a b * D c d = D (a*c+b*d) (a*d+b*c)) ?_ ?_ ?_ a b
  · intro a
    refine D_ind (P := fun c d => D a 0 * D c d = D (a*c+0*d) (a*d+0*c)) ?_ ?_ ?_ c d
    · intro c; rw [D_zero, D_zero, Nat.zero_mul, Nat.zero_mul, Nat.mul_zero, D_zero]; rfl
    · intro d; rw [D_zero, Nat.zero_mul, Nat.zero_mul, Nat.mul_zero]
      show Int.negOfNat (a * (d+1)) = _
      cases a * (d+1) <;> rfl
    · intro c d h
      rw [D_succ, h, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
      exact (D_shift (a*c) (a*d) a).symm
  · intro b
    refine D_ind (P := fun c d => D 0 (b+1) * D c d = D (0*c+(b+1)*d) (0*d+(b+1)*c)) ?_ ?_ ?_ c d
    · intro c; rw [D_zero, Nat.zero_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add]
      show Int.negOfNat ((b+1) * c) = _
      rw [Nat.zero_add]
      cases (b+1) * c <;> rfl
    · intro d; rw [Nat.zero_mul, Nat.zero_mul, Nat.mul_zero, D_zero, Nat.zero_add]; rfl
    · intro c d h
      rw [D_succ, h, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul,
        Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add]
      exact (D_shift ((b+1)*d) ((b+1)*c) (b+1)).symm
  · intro a b h
    rw [D_succ, h, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul,
      nat_swap (a*c) c (b*d) d, nat_swap (a*d) d (b*c) c, Nat.add_comm d c, D_shift]

/-! ### A small axiom-free commutative ring normaliser -/

class CR (R : Type) [Add R] [Mul R] [Neg R] [Sub R] where
  zero : R
  one : R
  isZero : R → Bool
  isZero_sound : ∀ a, isZero a = true → a = zero
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, zero + a = a
  add_neg : ∀ a : R, a + -a = zero
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, one * a = a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
  sub_def : ∀ a b : R, a - b = a + -b

instance : CR Int where
  zero := 0
  one := 1
  isZero a := match a with
    | .ofNat 0 => true
    | .ofNat (_+1) => false
    | .negSucc _ => false
  isZero_sound a h := by
    cases a with
    | ofNat n => cases n with
      | zero => rfl
      | succ n => cases h
    | negSucc n => cases h
  add_assoc a b c := by
    obtain ⟨a, a', rfl⟩ := D_rep a; obtain ⟨b, b', rfl⟩ := D_rep b; obtain ⟨c, c', rfl⟩ := D_rep c
    rw [D_add, D_add, D_add, D_add, Nat.add_assoc, Nat.add_assoc]
  add_comm a b := by
    obtain ⟨a, a', rfl⟩ := D_rep a; obtain ⟨b, b', rfl⟩ := D_rep b
    rw [D_add, D_add, Nat.add_comm a, Nat.add_comm a']
  zero_add a := by
    obtain ⟨a, a', rfl⟩ := D_rep a
    show D 0 0 + _ = _
    rw [D_add, Nat.zero_add, Nat.zero_add]
  add_neg a := by
    obtain ⟨a, a', rfl⟩ := D_rep a
    rw [D_neg, D_add]
    show _ = D 0 0
    refine D_eq ?_
    rw [Nat.zero_add, Nat.add_comm a a']; rfl
  mul_assoc a b c := by
    obtain ⟨a, a', rfl⟩ := D_rep a; obtain ⟨b, b', rfl⟩ := D_rep b; obtain ⟨c, c', rfl⟩ := D_rep c
    rw [D_mul, D_mul, D_mul, D_mul]
    rw [nat_add_mul, nat_add_mul, nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      Nat.mul_add, ← nat_mul_assoc, ← nat_mul_assoc, ← nat_mul_assoc, ← nat_mul_assoc,
      ← nat_mul_assoc, ← nat_mul_assoc, ← nat_mul_assoc, ← nat_mul_assoc]
    rw [nat_swap (a*b*c) (a'*b'*c) (a*b'*c') (a'*b*c'),
      nat_swap (a*b*c') (a'*b'*c') (a*b'*c) (a'*b*c),
      Nat.add_comm (a'*b'*c) (a'*b*c'), Nat.add_comm (a'*b'*c') (a'*b*c)]
  mul_comm a b := by
    obtain ⟨a, a', rfl⟩ := D_rep a; obtain ⟨b, b', rfl⟩ := D_rep b
    rw [D_mul, D_mul, Nat.mul_comm b a, Nat.mul_comm b' a', Nat.mul_comm b a', Nat.mul_comm b' a,
      Nat.add_comm (a'*b)]
  one_mul a := by
    obtain ⟨a, a', rfl⟩ := D_rep a
    show D 1 0 * _ = _
    rw [D_mul, Nat.one_mul, Nat.one_mul, Nat.zero_mul, Nat.zero_mul]; rfl
  mul_add a b c := by
    obtain ⟨a, a', rfl⟩ := D_rep a; obtain ⟨b, b', rfl⟩ := D_rep b; obtain ⟨c, c', rfl⟩ := D_rep c
    rw [D_add, D_mul, D_mul, D_mul, D_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      nat_swap (a*b), nat_swap (a*b')]
  sub_def a b := rfl

section
variable {R : Type} [Add R] [Mul R] [Neg R] [Sub R] [CR R]
open CR

theorem add_zero' (a : R) : a + zero = a := by rw [add_comm, zero_add]
theorem mul_one' (a : R) : a * one = a := by rw [mul_comm, one_mul]
theorem add_mul' (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]
theorem add_left_comm' (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]
theorem mul_left_comm' (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]
theorem add_cancel' {a b c : R} (h : a + b = a + c) : b = c := by
  have : -a + (a + b) = -a + (a + c) := congrArg (fun t => -a + t) h
  rwa [← add_assoc, ← add_assoc, add_comm (-a) a, add_neg, zero_add, zero_add] at this
theorem mul_zero' (a : R) : a * zero = zero := by
  refine add_cancel' (a := a * zero) ?_
  rw [← mul_add, zero_add, add_zero']
theorem neg_unique {a b : R} (h : a + b = zero) : b = -a :=
  add_cancel' (h.trans (add_neg a).symm)
theorem neg_add' (a b : R) : -(a + b) = -a + -b := by
  refine (neg_unique ?_).symm
  rw [add_assoc, add_left_comm' b, add_neg, add_zero', add_neg]
theorem neg_mul' (a b : R) : -(a * b) = -a * b := by
  refine (neg_unique ?_).symm
  rw [← add_mul', add_neg, mul_comm, mul_zero']
theorem neg_zero' : -(zero : R) = zero := (neg_unique (zero_add zero)).symm
theorem sub_eq_zero' {a b : R} (h : a + -b = zero) : a = b := by
  have h2 : -b + a = -b + b := by rw [add_comm, h, add_comm, add_neg]
  exact add_cancel' h2
end

inductive E (R : Type) where
  | var (i : Nat)
  | c (r : R)
  | add (a b : E R)
  | mul (a b : E R)
  | neg (a : E R)
  | sub (a b : E R)

def meq : List Nat → List Nat → Bool
  | [], [] => true
  | a :: l, b :: m => match Nat.beq a b with
    | true => meq l m
    | false => false
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem meq_sound : ∀ l m, meq l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: l, b :: m, h => by
    unfold meq at h
    cases hab : Nat.beq a b with
    | false => rw [hab] at h; cases h
    | true =>
      rw [hab] at h
      rw [Nat.eq_of_beq_eq_true hab, meq_sound l m h]

def mlt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: l, b :: m => match Nat.beq a b with
    | true => mlt l m
    | false => Nat.blt a b

def ins (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: l => match Nat.ble i j with
    | true => i :: j :: l
    | false => j :: ins i l

def mmul : List Nat → List Nat → List Nat
  | [], m => m
  | i :: l, m => ins i (mmul l m)

section
variable {R : Type} [Add R] [Mul R] [Neg R] [Sub R] [CR R]
open CR

abbrev P (R : Type) := List (List Nat × R)

def addT (m : List Nat) (c : R) : P R → P R
  | [] => [(m, c)]
  | (m', c') :: p => match meq m m' with
    | true => (m, c + c') :: p
    | false => match mlt m m' with
      | true => (m, c) :: (m', c') :: p
      | false => (m', c') :: addT m c p

def addP : P R → P R → P R
  | [], q => q
  | (m, c) :: p, q => addT m c (addP p q)

def mulT (m : List Nat) (c : R) : P R → P R
  | [] => []
  | (m', c') :: p => addT (mmul m m') (c * c') (mulT m c p)

def mulP : P R → P R → P R
  | [], _ => []
  | (m, c) :: p, q => addP (mulT m c q) (mulP p q)

def negP : P R → P R
  | [] => []
  | (m, c) :: p => (m, -c) :: negP p

def norm : E R → P R
  | .var i => [([i], one)]
  | .c r => [([], r)]
  | .add a b => addP (norm a) (norm b)
  | .mul a b => mulP (norm a) (norm b)
  | .neg a => negP (norm a)
  | .sub a b => addP (norm a) (negP (norm b))

def allZ : P R → Bool
  | [] => true
  | (_, c) :: p => match isZero c with
    | true => allZ p
    | false => false

def get : List R → Nat → R
  | [], _ => zero
  | a :: _, 0 => a
  | _ :: l, i+1 => get l i

def E.eval (l : List R) : E R → R
  | .var i => get l i
  | .c r => r
  | .add a b => a.eval l + b.eval l
  | .mul a b => a.eval l * b.eval l
  | .neg a => -(a.eval l)
  | .sub a b => a.eval l - b.eval l

def evM (l : List R) : List Nat → R
  | [] => one
  | i :: m => get l i * evM l m

def evP (l : List R) : P R → R
  | [] => zero
  | (m, c) :: p => c * evM l m + evP l p

theorem ins_ev (l : List R) (i : Nat) : ∀ m, evM l (ins i m) = get l i * evM l m
  | [] => rfl
  | j :: m => by
    unfold ins
    cases Nat.ble i j with
    | true => rfl
    | false =>
      show get l j * evM l (ins i m) = get l i * (get l j * evM l m)
      rw [ins_ev l i m, mul_left_comm']

theorem mmul_ev (l : List R) : ∀ m n, evM l (mmul m n) = evM l m * evM l n
  | [], n => (one_mul _).symm
  | i :: m, n => by
    show evM l (ins i (mmul m n)) = get l i * evM l m * evM l n
    rw [ins_ev, mmul_ev l m n, mul_assoc]

theorem addT_ev (l : List R) (m : List Nat) (c : R) :
    ∀ p, evP l (addT m c p) = c * evM l m + evP l p
  | [] => rfl
  | (m', c') :: p => by
    unfold addT
    cases h : meq m m' with
    | true =>
      cases meq_sound _ _ h
      show (c + c') * evM l m + evP l p = c * evM l m + (c' * evM l m + evP l p)
      rw [add_mul', add_assoc]
    | false =>
      cases mlt m m' with
      | true => rfl
      | false =>
        show c' * evM l m' + evP l (addT m c p) = c * evM l m + (c' * evM l m' + evP l p)
        rw [addT_ev l m c p, add_left_comm']

theorem addP_ev (l : List R) : ∀ p q : P R, evP l (addP p q) = evP l p + evP l q
  | [], q => (zero_add _).symm
  | (m, c) :: p, q => by
    show evP l (addT m c (addP p q)) = c * evM l m + evP l p + evP l q
    rw [addT_ev, addP_ev l p q, add_assoc]

theorem mulT_ev (l : List R) (m : List Nat) (c : R) :
    ∀ p, evP l (mulT m c p) = c * evM l m * evP l p
  | [] => (mul_zero' _).symm
  | (m', c') :: p => by
    show evP l (addT (mmul m m') (c * c') (mulT m c p)) = c * evM l m * (c' * evM l m' + evP l p)
    rw [addT_ev, mulT_ev l m c p, mmul_ev, mul_add, mul_assoc,
      mul_assoc c (evM l m), mul_assoc c (evM l m), mul_left_comm' c']

theorem mulP_ev (l : List R) : ∀ p q : P R, evP l (mulP p q) = evP l p * evP l q
  | [], q => by
    show zero = zero * evP l q
    rw [mul_comm, mul_zero']
  | (m, c) :: p, q => by
    show evP l (addP (mulT m c q) (mulP p q)) = (c * evM l m + evP l p) * evP l q
    rw [addP_ev, mulT_ev, mulP_ev l p q, add_mul']

theorem negP_ev (l : List R) : ∀ p : P R, evP l (negP p) = -(evP l p)
  | [] => neg_zero'.symm
  | (m, c) :: p => by
    show -c * evM l m + evP l (negP p) = -(c * evM l m + evP l p)
    rw [negP_ev l p, neg_add', neg_mul']

theorem norm_ev (l : List R) : ∀ e : E R, evP l (norm e) = e.eval l
  | .var i => by
    show one * (get l i * one) + zero = get l i
    rw [add_zero', one_mul, mul_one']
  | .c r => by
    show r * one + zero = r
    rw [add_zero', mul_one']
  | .add a b => by
    show evP l (addP (norm a) (norm b)) = a.eval l + b.eval l
    rw [addP_ev, norm_ev l a, norm_ev l b]
  | .mul a b => by
    show evP l (mulP (norm a) (norm b)) = a.eval l * b.eval l
    rw [mulP_ev, norm_ev l a, norm_ev l b]
  | .neg a => by
    show evP l (negP (norm a)) = -(a.eval l)
    rw [negP_ev, norm_ev l a]
  | .sub a b => by
    show evP l (addP (norm a) (negP (norm b))) = a.eval l - b.eval l
    rw [addP_ev, negP_ev, norm_ev l a, norm_ev l b, sub_def]

theorem allZ_ev (l : List R) : ∀ p : P R, allZ p = true → evP l p = zero
  | [], _ => rfl
  | (m, c) :: p, h => by
    unfold allZ at h
    cases hc : isZero c with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h
      show c * evM l m + evP l p = zero
      rw [isZero_sound c hc, allZ_ev l p h, mul_comm, mul_zero', zero_add]

class Look (l : List R) (a : R) (i : outParam Nat) : Prop where
  eq : get l i = a
instance (priority := high) (a : R) (l : List R) : Look (a :: l) a 0 := ⟨rfl⟩
instance (a b : R) (l : List R) (i : Nat) [h : Look l a i] : Look (b :: l) a (i+1) := ⟨h.eq⟩

class Reify (l : List R) (a : R) (e : outParam (E R)) : Prop where
  eq : e.eval l = a
instance (priority := low) (l : List R) (a : R) (i : Nat) [h : Look l a i] :
  Reify l a (.var i) := ⟨h.eq⟩
instance (l : List R) (a b : R) (e f : E R) [h : Reify l a e] [k : Reify l b f] :
    Reify l (a + b) (.add e f) := ⟨by rw [← h.eq, ← k.eq]; rfl⟩
instance (l : List R) (a b : R) (e f : E R) [h : Reify l a e] [k : Reify l b f] :
    Reify l (a * b) (.mul e f) := ⟨by rw [← h.eq, ← k.eq]; rfl⟩
instance (l : List R) (a b : R) (e f : E R) [h : Reify l a e] [k : Reify l b f] :
    Reify l (a - b) (.sub e f) := ⟨by rw [← h.eq, ← k.eq]; rfl⟩
instance (l : List R) (a : R) (e : E R) [h : Reify l a e] :
    Reify l (-a) (.neg e) := ⟨by rw [← h.eq]; rfl⟩

theorem sound (l : List R) {a b : R} (e f : E R) [h : Reify l a e] [k : Reify l b f]
    (H : allZ (norm (.sub e f)) = true) : a = b := by
  have := (norm_ev l (.sub e f)).symm.trans (allZ_ev l _ H)
  rw [← h.eq, ← k.eq]
  refine sub_eq_zero' ?_
  rw [← sub_def]; exact this
end

macro "int_lits" ns:num* : command => do
  let cs ← ns.mapM fun n => `(instance (l : List Int) : Reify l ($n : Int) (.c ($n : Int)) := ⟨rfl⟩)
  return ⟨Lean.mkNullNode cs⟩
int_lits 0 1 2 3 4 5 6 8 9 25 27 50 621

macro "cring" "[" ts:term,* "]" : tactic =>
  `(tactic| exact sound [$ts,*] _ _ (by decide +kernel))

/-- linear combination from one hypothesis -/
theorem lc {R : Type} [Add R] [Mul R] [Neg R] [Sub R] [CR R] {a b l r : R} (c : R) (h : l = r)
    (H : a - b = c * (l - r)) : a = b := by
  rw [h, CR.sub_def, CR.sub_def, CR.add_neg, mul_zero'] at H
  exact sub_eq_zero' H

set_option synthInstance.maxSize 512

theorem lc2 {R : Type} [Add R] [Mul R] [Neg R] [Sub R] [CR R] {a b l r l' r' : R} (c c' : R)
    (h : l = r) (h' : l' = r') (H : a - b = c * (l - r) + c' * (l' - r')) : a = b := by
  rw [h, h', CR.sub_def, CR.sub_def, CR.sub_def, CR.add_neg, CR.add_neg, mul_zero', mul_zero',
    CR.zero_add] at H
  exact sub_eq_zero' H

theorem lc3 {R : Type} [Add R] [Mul R] [Neg R] [Sub R] [CR R] {a b l r l' r' l'' r'' : R}
    (c c' c'' : R) (h : l = r) (h' : l' = r') (h'' : l'' = r'')
    (H : a - b = c * (l - r) + c' * (l' - r') + c'' * (l'' - r'')) : a = b := by
  rw [h, h', h'', CR.sub_def, CR.sub_def, CR.sub_def, CR.sub_def, CR.add_neg, CR.add_neg,
    CR.add_neg, mul_zero', mul_zero', mul_zero', CR.zero_add, CR.zero_add] at H
  exact sub_eq_zero' H

/-! ### Nonnegative integers -/

def NN (x : Int) : Prop := ∃ n : Nat, x = Int.ofNat n

theorem nn_nat (n : Nat) : NN (Int.ofNat n) := ⟨n, rfl⟩
theorem nn_add {x y : Int} : NN x → NN y → NN (x + y) := by
  rintro ⟨m, rfl⟩ ⟨n, rfl⟩; exact ⟨m+n, rfl⟩
theorem nn_mul {x y : Int} : NN x → NN y → NN (x * y) := by
  rintro ⟨m, rfl⟩ ⟨n, rfl⟩; exact ⟨m*n, rfl⟩
theorem nn_sq (x : Int) : NN (x * x) := by
  cases x with
  | ofNat n => exact ⟨n*n, rfl⟩
  | negSucc n => exact ⟨(n+1)*(n+1), rfl⟩
theorem nn_tot (x : Int) : NN x ∨ NN (-x - 1) := by
  cases x with
  | ofNat n => exact .inl ⟨n, rfl⟩
  | negSucc n => exact .inr ⟨n, (D_succ n 0).trans (D_zero n)⟩
theorem nn_false {x : Int} (n : Nat) (h : NN x) (e : x = Int.negSucc n) : False := by
  obtain ⟨m, rfl⟩ := h; cases e
theorem sq_pos (y : Int) : y = 0 ∨ NN (y * y - 1) := by
  cases y with
  | ofNat n => cases n with
    | zero => exact .inl rfl
    | succ n => exact .inr ⟨(n+1)*n+n, (D_succ _ 0).trans (D_zero _)⟩
  | negSucc n => exact .inr ⟨(n+1)*n+n, (D_succ _ 0).trans (D_zero _)⟩

theorem nle {m n : Nat} (h : m ≤ n) : ∃ k, n = m + k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => obtain ⟨k, rfl⟩ := ih; exact ⟨k+1, rfl⟩

theorem ndiv (n : Nat) (hn : 0 < n) : ∀ m, ∃ q r, m = n * q + r ∧ r < n
  | 0 => ⟨0, 0, rfl, hn⟩
  | m+1 => by
    obtain ⟨q, r, h, hr⟩ := ndiv n hn m
    cases Nat.eq_or_lt_of_le hr with
    | inl e => exact ⟨q+1, 0, by rw [h, Nat.mul_succ]; exact congrArg (n * q + ·) e, hn⟩
    | inr l => exact ⟨q, r+1, by rw [h]; rfl, l⟩

theorem round_nat (n : Nat) (hn : 0 < n) (m : Nat) :
    ∃ q : Int, NN (Int.ofNat n - 2 * (Int.ofNat m - Int.ofNat n * q)) ∧
      NN (Int.ofNat n + 2 * (Int.ofNat m - Int.ofNat n * q)) := by
  obtain ⟨q, r, h, hr⟩ := ndiv n hn m
  have hm : Int.ofNat m = Int.ofNat n * Int.ofNat q + Int.ofNat r := congrArg Int.ofNat h
  cases Nat.le_total (2*r) n with
  | inl l =>
    obtain ⟨k, hk⟩ := nle l
    have hk : Int.ofNat n = 2 * Int.ofNat r + Int.ofNat k := congrArg Int.ofNat hk
    refine ⟨Int.ofNat q, ⟨k, ?_⟩, ?_⟩
    · exact lc2 (-2) 1 hm hk
        (by cring [Int.ofNat m, Int.ofNat n, Int.ofNat q, Int.ofNat r, Int.ofNat k])
    · refine Eq.mpr (congrArg NN ?_) (nn_nat (n + 2*r))
      show _ = Int.ofNat n + 2 * Int.ofNat r
      exact lc 2 hm (by cring [Int.ofNat m, Int.ofNat n, Int.ofNat q, Int.ofNat r])
  | inr l =>
    obtain ⟨k, hk⟩ := nle l
    obtain ⟨j, hj⟩ := nle hr
    have hk : 2 * Int.ofNat r = Int.ofNat n + Int.ofNat k := congrArg Int.ofNat hk
    have hj : Int.ofNat n = Int.ofNat r + 1 + Int.ofNat j := congrArg Int.ofNat hj
    refine ⟨Int.ofNat q + 1, ?_, ⟨k, ?_⟩⟩
    · refine Eq.mpr (congrArg NN ?_) (nn_nat (n + 2*(1+j)))
      show _ = Int.ofNat n + 2 * (1 + Int.ofNat j)
      exact lc2 (-2) 2 hm hj
        (by cring [Int.ofNat m, Int.ofNat n, Int.ofNat q, Int.ofNat r, Int.ofNat j])
    · exact lc2 2 1 hm hk
        (by cring [Int.ofNat m, Int.ofNat n, Int.ofNat q, Int.ofNat r, Int.ofNat k])

theorem round (n : Nat) (hn : 0 < n) (p : Int) :
    ∃ q : Int, NN (Int.ofNat n - 2 * (p - Int.ofNat n * q)) ∧
      NN (Int.ofNat n + 2 * (p - Int.ofNat n * q)) := by
  cases p with
  | ofNat m => exact round_nat n hn m
  | negSucc m =>
    obtain ⟨q, h1, h2⟩ := round_nat n hn (m+1)
    refine ⟨-q, ?_, ?_⟩
    · refine Eq.mpr (congrArg NN ?_) h2
      show Int.ofNat n - 2 * (-(Int.ofNat (m+1)) - Int.ofNat n * -q) = _
      cring [Int.ofNat n, Int.ofNat (m+1), q]
    · refine Eq.mpr (congrArg NN ?_) h1
      show Int.ofNat n + 2 * (-(Int.ofNat (m+1)) - Int.ofNat n * -q) = _
      cring [Int.ofNat n, Int.ofNat (m+1), q]

theorem mod3 (x : Int) : ∃ q s : Int, x = 3 * q + s ∧ (s = 0 ∨ s = 1 ∨ s = -1) := by
  obtain ⟨q, h1, h2⟩ := round 3 (by decide) x
  refine ⟨q, x - 3 * q, by cring [x, q], ?_⟩
  change NN (3 - 2 * (x - 3 * q)) at h1
  change NN (3 + 2 * (x - 3 * q)) at h2
  generalize x - 3 * q = s at h1 h2
  match s, h1, h2 with
  | .ofNat 0, _, _ => exact .inl rfl
  | .ofNat 1, _, _ => exact .inr (.inl rfl)
  | .ofNat (k+2), h1, _ =>
    refine (nn_false 0 (nn_add h1 (nn_nat (2*k))) ?_).elim
    show 3 - 2 * (Int.ofNat k + 2) + 2 * Int.ofNat k = -1
    cring [Int.ofNat k]
  | .negSucc 0, _, _ => exact .inr (.inr rfl)
  | .negSucc (k+1), _, h2 =>
    refine (nn_false 0 (nn_add h2 (nn_nat (2*k))) ?_).elim
    show 3 + 2 * (-(Int.ofNat k + 2)) + 2 * Int.ofNat k = -1
    cring [Int.ofNat k]

/-! ### Eisenstein integers `re + im * ω` -/

structure Eis where
  re : Int
  im : Int

namespace Eis
instance : Add Eis := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg Eis := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub Eis := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul Eis := ⟨fun a b =>
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re - a.im * b.im⟩⟩
instance (n : Nat) : OfNat Eis n := ⟨⟨Int.ofNat n, 0⟩⟩

theorem ext' {a b : Eis} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

def W : Eis := ⟨0, 1⟩
def L : Eis := ⟨1, -1⟩
end Eis
open Eis

instance : CR Eis where
  zero := 0
  one := 1
  isZero a := match CR.isZero a.re with
    | true => CR.isZero a.im
    | false => false
  isZero_sound a h := by
    change (match CR.isZero a.re with | true => CR.isZero a.im | false => false) = true at h
    cases h1 : CR.isZero a.re with
    | false => rw [h1] at h; cases h
    | true => rw [h1] at h; exact ext' (CR.isZero_sound _ h1) (CR.isZero_sound _ h)
  add_assoc a b c := ext' (CR.add_assoc _ _ _) (CR.add_assoc _ _ _)
  add_comm a b := ext' (CR.add_comm _ _) (CR.add_comm _ _)
  zero_add a := ext' (CR.zero_add _) (CR.zero_add _)
  add_neg a := ext' (CR.add_neg _) (CR.add_neg _)
  mul_assoc a b c := by
    obtain ⟨a, a'⟩ := a; obtain ⟨b, b'⟩ := b; obtain ⟨c, c'⟩ := c
    refine ext' ?_ ?_
    · show (a*b-a'*b')*c-(a*b'+a'*b-a'*b')*c' = a*(b*c-b'*c')-a'*(b*c'+b'*c-b'*c')
      cring [a, a', b, b', c, c']
    · show (a*b-a'*b')*c'+(a*b'+a'*b-a'*b')*c-(a*b'+a'*b-a'*b')*c' =
        a*(b*c'+b'*c-b'*c')+a'*(b*c-b'*c')-a'*(b*c'+b'*c-b'*c')
      cring [a, a', b, b', c, c']
  mul_comm a b := by
    obtain ⟨a, a'⟩ := a; obtain ⟨b, b'⟩ := b
    refine ext' ?_ ?_
    · show a*b-a'*b' = b*a-b'*a'
      cring [a, a', b, b']
    · show a*b'+a'*b-a'*b' = b*a'+b'*a-b'*a'
      cring [a, a', b, b']
  one_mul a := by
    obtain ⟨a, a'⟩ := a
    refine ext' ?_ ?_
    · show 1*a-0*a' = a
      cring [a, a']
    · show 1*a'+0*a-0*a' = a'
      cring [a, a']
  mul_add a b c := by
    obtain ⟨a, a'⟩ := a; obtain ⟨b, b'⟩ := b; obtain ⟨c, c'⟩ := c
    refine ext' ?_ ?_
    · show a*(b+c)-a'*(b'+c') = a*b-a'*b'+(a*c-a'*c')
      cring [a, a', b, b', c, c']
    · show a*(b'+c')+a'*(b+c)-a'*(b'+c') = a*b'+a'*b-a'*b'+(a*c'+a'*c-a'*c')
      cring [a, a', b, b', c, c']
  sub_def a b := rfl

instance (l : List Eis) : Reify l (0 : Eis) (.c 0) := ⟨rfl⟩
instance (l : List Eis) : Reify l (1 : Eis) (.c 1) := ⟨rfl⟩
instance (l : List Eis) : Reify l (2 : Eis) (.c 2) := ⟨rfl⟩
instance (l : List Eis) : Reify l (3 : Eis) (.c 3) := ⟨rfl⟩
instance (l : List Eis) : Reify l W (.c W) := ⟨rfl⟩
instance (l : List Eis) : Reify l L (.c L) := ⟨rfl⟩

/-! ### The norm -/

def N (a : Eis) : Int := a.re * a.re - a.re * a.im + a.im * a.im
def nrm (a : Eis) : Nat := (N a).natAbs

theorem N_nn (a : Eis) : NN (N a) := by
  obtain ⟨x, y⟩ := a
  cases nn_tot (N ⟨x, y⟩) with
  | inl h => exact h
  | inr h =>
    refine (nn_false 3 (nn_add (nn_add (nn_sq (2*x-y)) (nn_mul (nn_nat 3) (nn_sq y)))
      (nn_mul (nn_nat 4) h)) ?_).elim
    show (2*x-y)*(2*x-y) + 3*(y*y) + 4*(-(x*x-x*y+y*y)-1) = -4
    cring [x, y]

theorem N_nrm (a : Eis) : N a = Int.ofNat (nrm a) := by
  obtain ⟨n, h⟩ := N_nn a
  unfold nrm; rw [h]; rfl

theorem N_mul (a b : Eis) : N (a * b) = N a * N b := by
  obtain ⟨a, a'⟩ := a; obtain ⟨b, b'⟩ := b
  show (a*b-a'*b')*(a*b-a'*b') - (a*b-a'*b')*(a*b'+a'*b-a'*b') + (a*b'+a'*b-a'*b')*(a*b'+a'*b-a'*b')
    = (a*a-a*a'+a'*a')*(b*b-b*b'+b'*b')
  cring [a, a', b, b']

theorem ofNat_inj {m n : Nat} (h : Int.ofNat m = Int.ofNat n) : m = n := by cases h; rfl

theorem nrm_mul (a b : Eis) : nrm (a * b) = nrm a * nrm b :=
  ofNat_inj (((N_nrm _).symm.trans (N_mul a b)).trans (by rw [N_nrm a, N_nrm b]; rfl))

theorem im_zero (x y : Int) (h : x*x-x*y+y*y = 0) : y = 0 := by
  cases sq_pos y with
  | inl h => exact h
  | inr k =>
    refine (nn_false 2 (nn_add (nn_sq (2*x-y)) (nn_mul (nn_nat 3) k)) ?_).elim
    show (2*x-y)*(2*x-y) + 3*(y*y-1) = -3
    exact lc 4 h (by cring [x, y])

theorem nrm_zero {a : Eis} (h : nrm a = 0) : a = 0 := by
  have h := (N_nrm a).trans (congrArg Int.ofNat h)
  obtain ⟨x, y⟩ := a
  exact ext' (im_zero y x (lc 1 (show x*x-x*y+y*y = 0 from h) (by cring [x, y]))) (im_zero x y h)

theorem nrm_pos {a : Eis} (h : a ≠ 0) : 0 < nrm a :=
  Nat.pos_of_ne_zero fun k => h (nrm_zero k)

theorem dec0 (a : Eis) : a = 0 ∨ a ≠ 0 :=
  match Nat.decEq (nrm a) 0 with
  | .isTrue h => .inl (nrm_zero h)
  | .isFalse h => .inr fun k => h (by rw [k]; rfl)

theorem mul_ne {a b : Eis} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h => by
  have := Nat.mul_pos (nrm_pos ha) (nrm_pos hb)
  rw [← nrm_mul, h] at this
  exact Nat.lt_irrefl _ this

theorem cancel {a b c : Eis} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  cases dec0 (b - c) with
  | inl k => exact lc 1 k (by cring [b, c])
  | inr k => exact (mul_ne ha k (lc 1 h (by cring [a, b, c]))).elim

theorem ne_left {a b : Eis} (h : a * b ≠ 0) : a ≠ 0 := fun k => h (by rw [k]; cring [b])
theorem ne_right {a b : Eis} (h : a * b ≠ 0) : b ≠ 0 := fun k => h (by rw [k]; cring [a])

/-! ### Euclidean division, Bezout -/

theorem euclid (a b : Eis) (hb : b ≠ 0) : ∃ q, nrm (a - b * q) < nrm b := by
  have hn := nrm_pos hb
  obtain ⟨q, h1, h2⟩ := round (nrm b) hn (a.re * (b.re - b.im) + a.im * b.im)
  obtain ⟨r, h3, h4⟩ := round (nrm b) hn (a.im * b.re - a.re * b.im)
  refine ⟨⟨q, r⟩, ?_⟩
  cases Nat.lt_or_ge (nrm (a - b * ⟨q, r⟩)) (nrm b) with
  | inl h => exact h
  | inr h =>
    obtain ⟨k, hk⟩ := nle h
    obtain ⟨j, hj⟩ := nle hn
    have hM : N (a - b * ⟨q, r⟩) = N b + Int.ofNat k := by
      rw [N_nrm, N_nrm]; exact congrArg Int.ofNat hk
    have hj : N b = 1 + Int.ofNat j := by
      rw [N_nrm]; exact (congrArg Int.ofNat hj).trans
        (congrArg Int.ofNat (Nat.add_comm _ _) |>.trans (CR.add_comm (Int.ofNat j) 1))
    rw [← N_nrm] at h1 h2 h3 h4
    obtain ⟨a, a'⟩ := a; obtain ⟨b, b'⟩ := b
    change NN (N ⟨b, b'⟩ - 2 * (a*(b-b')+a'*b' - N ⟨b, b'⟩ * q)) at h1
    change NN (N ⟨b, b'⟩ + 2 * (a*(b-b')+a'*b' - N ⟨b, b'⟩ * q)) at h2
    change NN (N ⟨b, b'⟩ - 2 * (a'*b-a*b' - N ⟨b, b'⟩ * r)) at h3
    change NN (N ⟨b, b'⟩ + 2 * (a'*b-a*b' - N ⟨b, b'⟩ * r)) at h4
    have key : N ⟨b, b'⟩ * N (⟨a, a'⟩ - ⟨b, b'⟩ * ⟨q, r⟩) =
        (a*(b-b')+a'*b' - N ⟨b, b'⟩ * q) * (a*(b-b')+a'*b' - N ⟨b, b'⟩ * q)
        - (a*(b-b')+a'*b' - N ⟨b, b'⟩ * q) * (a'*b-a*b' - N ⟨b, b'⟩ * r)
        + (a'*b-a*b' - N ⟨b, b'⟩ * r) * (a'*b-a*b' - N ⟨b, b'⟩ * r) := by
      show (b*b-b*b'+b'*b') * ((a-(b*q-b'*r))*(a-(b*q-b'*r)) - (a-(b*q-b'*r))*(a'-(b*r+b'*q-b'*r))
          + (a'-(b*r+b'*q-b'*r))*(a'-(b*r+b'*q-b'*r))) =
        (a*(b-b')+a'*b' - (b*b-b*b'+b'*b') * q) * (a*(b-b')+a'*b' - (b*b-b*b'+b'*b') * q)
        - (a*(b-b')+a'*b' - (b*b-b*b'+b'*b') * q) * (a'*b-a*b' - (b*b-b*b'+b'*b') * r)
        + (a'*b-a*b' - (b*b-b*b'+b'*b') * r) * (a'*b-a*b' - (b*b-b*b'+b'*b') * r)
      cring [a, a', b, b', q, r]
    rw [hM] at key
    generalize a*(b-b')+a'*b' - N ⟨b, b'⟩ * q = s at *
    generalize a'*b-a*b' - N ⟨b, b'⟩ * r = t at *
    have hnn := N_nn ⟨b, b'⟩
    generalize N ⟨b, b'⟩ = n at *
    have T := nn_add (nn_add (nn_add
      (nn_mul (nn_nat 2) (nn_mul h1 h2)) (nn_mul (nn_nat 2) (nn_mul h3 h4)))
      (nn_add (nn_mul h1 h3) (nn_mul h2 h4)))
      (nn_add (nn_mul (nn_nat 8) (nn_mul hnn (nn_nat k)))
        (nn_add (nn_mul (nn_nat 4) (nn_nat j)) (nn_mul (nn_nat 2) (nn_mul (nn_nat j) (nn_nat j)))))
    refine (nn_false 1 T ?_).elim
    show 2*((n-2*s)*(n+2*s)) + 2*((n-2*t)*(n+2*t)) + ((n-2*s)*(n-2*t)+(n+2*s)*(n+2*t))
      + (8*(n*Int.ofNat k) + (4*Int.ofNat j + 2*(Int.ofNat j*Int.ofNat j))) = -2
    exact lc2 8 (-2*(n+1+Int.ofNat j)) key hj (by cring [n, s, t, Int.ofNat k, Int.ofNat j])

theorem bezout : ∀ (n : Nat) (b : Eis), nrm b < n → ∀ a : Eis,
    ∃ d s t x y, a = d * x ∧ b = d * y ∧ d = s * a + t * b
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n+1, b, h, a => by
    cases dec0 b with
    | inl hb =>
      exact ⟨a, 1, 0, 1, 0, by cring [a], by rw [hb]; cring [a], by cring [a, b]⟩
    | inr hb =>
      obtain ⟨q, hq⟩ := euclid a b hb
      obtain ⟨d, s, t, x, y, h1, h2, h3⟩ :=
        bezout n (a - b * q) (Nat.lt_of_lt_of_le hq (Nat.le_of_lt_succ h)) b
      exact ⟨d, t, s - t * q, y + x * q, x, lc2 1 q h2 h1 (by cring [a, b, q, d, x, y]), h1,
        lc 1 h3 (by cring [a, b, q, d, s, t])⟩

def Cop (a b : Eis) : Prop := ∃ u v : Eis, u * a + v * b = 1

/-- If `d³ ∣ c³` then `d ∣ c`. -/
theorem dvd_cube {d w c : Eis} (hd : d ≠ 0) (h : d*d*d*w = c*c*c) : ∃ e, c = d * e := by
  obtain ⟨g, s, t, x, y, h1, h2, h3⟩ := bezout _ c (Nat.lt_succ_self _) d
  subst h1; subst h2
  have hg := ne_left hd
  have h4 : s * x + t * y = 1 := cancel hg (lc (-1) h3 (by cring [g, s, t, x, y]))
  have h5 : x*x*x*w = y*y*y :=
    cancel (mul_ne (mul_ne hg hg) hg) (lc 1 h (by cring [g, x, y, w]))
  refine ⟨(s*s*s*x*x + 3*s*s*t*x*y + 3*s*t*t*y*y + t*t*t*x*x*w) * y, ?_⟩
  exact lc2 (-(g*y)*((s*x+t*y)*(s*x+t*y) + (s*x+t*y) + 1)) (-(g*y*t*t*t)) h4 h5
    (by cring [g, s, t, x, y, w])

/-- In a product of coprimes equal to a unit times a cube, each factor is a unit times a cube. -/
theorem split_cube {a b c e e' : Eis} (he : e * e' = 1) (ha : a ≠ 0) (hab : Cop a b)
    (h : a * b = e * (c*c*c)) : ∃ d u u', u * u' = 1 ∧ a = u * (d*d*d) := by
  obtain ⟨p, q, hpq⟩ := hab
  obtain ⟨g, s, t, x, y, h1, h2, h3⟩ := bezout _ c (Nat.lt_succ_self _) a
  have hc : c*c*c = e' * (a*b) := lc2 (-(c*c*c)) (-e') he h (by cring [a, b, c, e, e'])
  -- `g³ = a * K` and `a = m * g³`
  have hK : g*g*g = a * (s*s*s*a*a + 3*s*s*t*a*c + 3*s*t*t*c*c + t*t*t*e'*b) :=
    lc2 (g*g + g*(s*a+t*c) + (s*a+t*c)*(s*a+t*c)) (t*t*t) h3 hc (by cring [a, b, c, e', g, s, t])
  have hm : a = (p*p*x*x*x + e*y*y*y*(2*p*q*a + q*q*b)) * (g*g*g) := by
    have h5 : a = p*p*(a*a*a) + a*b*(2*p*q*a + q*q*b) :=
      lc (-(a*(p*a+q*b+1))) hpq (by cring [a, b, p, q])
    rw [h] at h5
    have h6 : a*a*a = g*g*g*(x*x*x) :=
      lc (a*a + a*(g*x) + (g*x)*(g*x)) h1 (by cring [a, g, x])
    have h7 : c*c*c = g*g*g*(y*y*y) :=
      lc (c*c + c*(g*y) + (g*y)*(g*y)) h2 (by cring [c, g, y])
    exact lc3 1 (p*p) (e*(2*p*q*a + q*q*b)) h5 h6 h7 (by cring [a, b, c, e, g, p, q, x, y])
  generalize p*p*x*x*x + e*y*y*y*(2*p*q*a + q*q*b) = m at hm
  generalize s*s*s*a*a + 3*s*s*t*a*c + 3*s*t*t*c*c + t*t*t*e'*b = K at hK
  exact ⟨g, m, K, cancel ha (lc2 (-1) (-m) hm hK (by cring [a, m, K, g])), hm⟩

/-! ### Residues modulo `L = 1 - ω` -/

theorem res (a : Eis) : ∃ b, a = L * b ∨ a = 1 + L * b ∨ a = -1 + L * b := by
  obtain ⟨x, y⟩ := a
  obtain ⟨q, s, h, hs⟩ := mod3 (x + y)
  refine ⟨⟨x - s - q, q⟩, ?_⟩
  have key : (⟨x, y⟩ : Eis) = ⟨s, 0⟩ + L * ⟨x - s - q, q⟩ := by
    refine ext' ?_ ?_
    · show x = s + (1 * (x - s - q) - (-1) * q)
      cring [x, s, q]
    · show y = 0 + (1 * q + (-1) * (x - s - q) - (-1) * q)
      exact lc 1 h (by cring [x, y, s, q])
  rcases hs with hs | hs | hs
  · subst hs; exact .inl (key.trans (CR.zero_add _))
  · subst hs; exact .inr (.inl key)
  · subst hs; exact .inr (.inr key)

theorem cube_res (a : Eis) : (∃ b, a = L * b) ∨
    ∃ s k, (s = 1 ∨ s = -1) ∧ a*a*a = s + L*L*L*k := by
  obtain ⟨b, h | h | h⟩ := res a
  · exact .inl ⟨b, h⟩
  · refine .inr ⟨1, -(W*W*b) - W*W*L*(b*b) + b*b*b, .inl rfl, ?_⟩
    rw [h]; cring [b]
  · refine .inr ⟨-1, -(W*W*b) + W*W*L*(b*b) + b*b*b, .inr rfl, ?_⟩
    rw [h]; cring [b]

theorem sq_one {s : Eis} (h : s = 1 ∨ s = -1) : s * s = 1 := by
  cases h with
  | inl h => rw [h]; cring []
  | inr h => rw [h]; cring []

theorem fermat (a : Eis) : ∃ k, a*a*a = a + L * k := by
  obtain ⟨b, h | h | h⟩ := res a
  · exact ⟨L*L*(b*b*b) - b, by rw [h]; cring [b]⟩
  · exact ⟨-(W*W*L*L*b) - W*W*L*L*L*(b*b) + L*L*b*b*b - b, by rw [h]; cring [b]⟩
  · exact ⟨-(W*W*L*L*b) + W*W*L*L*L*(b*b) + L*L*b*b*b - b, by rw [h]; cring [b]⟩

theorem nat_absurd {k n c : Nat} (h : k * n = c) (h0 : 0 < c) (h1 : c < k) : False := by
  cases n with
  | zero => rw [Nat.mul_zero] at h; rw [← h] at h0; exact Nat.lt_irrefl _ h0
  | succ n =>
    rw [← h, Nat.mul_succ] at h1
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_left k (k*n)) h1)

theorem nat_one {m n : Nat} (h : m * n = 1) : m = 1 := by
  match m, h with
  | 0, h => rw [Nat.zero_mul] at h; cases h
  | 1, _ => rfl
  | m+2, h => exact (nat_absurd h (by decide) (Nat.succ_lt_succ (Nat.succ_pos m))).elim

theorem L_unit {k : Eis} (h : L * k = 1) : False :=
  nat_absurd (k := 3) ((nrm_mul L k).symm.trans (congrArg nrm h)) (by decide) (by decide)

theorem L3 (k : Eis) : nrm (L*L*L*k) = 27 * nrm k := nrm_mul (L*L*L) k

/-- a unit congruent to `-1` modulo `L³` is `-1` -/
theorem unit_res {u u' k : Eis} (hu : u * u' = 1) (h : 1 + u = L*L*L*k) : 1 + u = 0 := by
  have h1 : nrm u * nrm u' = 1 := (nrm_mul u u').symm.trans (congrArg nrm hu)
  have h1 : nrm u = 1 := nat_one h1
  have h1 : N u = 1 := (N_nrm u).trans (congrArg Int.ofNat h1)
  have h2 : N (1 + u) = 27 * Int.ofNat (nrm k) := by
    rw [N_nrm, h, L3]; rfl
  cases hk : nrm k with
  | zero =>
    rw [h, nrm_zero hk]; cring []
  | succ n =>
    rw [hk] at h2
    obtain ⟨x, y⟩ := u
    have h1 : x*x-x*y+y*y = 1 := h1
    have h2 : (1+x)*(1+x) - (1+x)*(0+y) + (0+y)*(0+y) = 27 * (Int.ofNat n + 1) := h2
    have h3 : 2*x-y = 27 * Int.ofNat n + 25 :=
      lc2 (-1) 1 h1 h2 (by cring [x, y, Int.ofNat n])
    refine (nn_false 620 (nn_add (nn_mul (nn_nat 3) (nn_sq y))
      (nn_mul (nn_nat (27*n)) (nn_nat (27*n+50)))) ?_).elim
    show 3*(y*y) + 27*Int.ofNat n * (27*Int.ofNat n+50) = -621
    exact lc2 4 (-(2*x-y + (27*Int.ofNat n+25))) h1 h3 (by cring [x, y, Int.ofNat n])

/-! ### The descent -/

/-- induction hypothesis: no solution of `x³ + y³ + e z³ = 0` with `L ∣ z`, `N z < n` -/
def IH (n : Nat) : Prop := ∀ x y z z' e e' : Eis, nrm z < n → e * e' = 1 → Cop x y →
  x*x*x + y*y*y + e*(z*z*z) = 0 → z = L * z' → z ≠ 0 → False

theorem fin {P Q R p w e e' : Eis} (hs : P + Q + R = 0) (hc : Cop P Q) (hP : P = L * p)
    (he : e * e' = 1) (hw : w ≠ 0) (h : P * Q * R = e * (w*w*w)) (ih : IH (nrm w + 1)) :
    False := by
  have he0 : e ≠ 0 := fun k => by
    rw [k] at he
    have h0 : (0:Eis) = 1 := lc 1 he (by cring [e'])
    exact absurd (congrArg nrm h0) (by decide)
  have h0 : P * Q * R ≠ 0 := by rw [h]; exact mul_ne he0 (mul_ne (mul_ne hw hw) hw)
  have hP0 := ne_left (ne_left h0)
  have hQ0 := ne_right (ne_left h0)
  have hR0 := ne_right h0
  obtain ⟨u, v, huv⟩ := hc
  have c1 : Cop P (Q*R) := ⟨u*u*P + 2*u*v*Q - v*v*Q, -(v*v),
    lc2 (u*P+v*Q+1) (-(v*v*Q)) huv hs (by cring [P, Q, R, u, v])⟩
  have c2 : Cop Q (P*R) := ⟨v*v*Q + 2*u*v*P - u*u*P, -(u*u),
    lc2 (u*P+v*Q+1) (-(u*u*P)) huv hs (by cring [P, Q, R, u, v])⟩
  have huv' : (v-u)*Q + (-u)*R = 1 := lc2 1 (-u) huv hs (by cring [P, Q, R, u, v])
  have c3 : Cop R (P*Q) := ⟨u*u*R - 2*u*(v-u)*Q - (v-u)*(v-u)*Q, -((v-u)*(v-u)),
    lc2 ((v-u)*Q + (-u)*R + 1) (-((v-u)*(v-u)*Q)) huv' hs (by cring [P, Q, R, u, v])⟩
  obtain ⟨α, e1, e1', he1, h1⟩ := split_cube (c := w) he hP0 c1 (lc 1 h (by cring [P, Q, R, e, w]))
  obtain ⟨β, e2, e2', he2, h2⟩ := split_cube (c := w) he hQ0 c2 (lc 1 h (by cring [P, Q, R, e, w]))
  obtain ⟨γ, e3, e3', he3, h3⟩ := split_cube (c := w) he hR0 c3 (lc 1 h (by cring [P, Q, R, e, w]))
  -- `α` is divisible by `L`
  have hα : ∃ a, α = L * a := by
    cases cube_res α with
    | inl h => exact h
    | inr h =>
      obtain ⟨s, k, hs1, hk⟩ := h
      have hss := sq_one hs1
      refine (L_unit (k := s*e1'*p - s*L*L*k) ?_).elim
      rw [hk] at h1
      rw [h1] at hP
      exact lc3 (-(s*e1')) (e1*e1') (1 + s*L*L*L*k) hP hss he1 (by cring [p, s, e1, e1', k])
  obtain ⟨a, ha⟩ := hα
  cases cube_res β with
  | inl hb =>
    obtain ⟨b, hb⟩ := hb
    refine L_unit (k := u*p + v*e2*L*L*b*b*b) ?_
    rw [hb] at h2
    exact lc3 1 (-u) (-v) huv hP h2 (by cring [P, Q, u, v, p, e2, b])
  | inr hb =>
  cases cube_res γ with
  | inl hg =>
    obtain ⟨b, hb⟩ := hg
    refine L_unit (k := u*p - v*p - v*e3*L*L*b*b*b) ?_
    rw [hb] at h3
    have hs' : Q = -P - R := lc 1 hs (by cring [P, Q, R])
    rw [hs'] at huv
    exact lc3 1 (v-u) v huv hP h3 (by cring [P, R, u, v, p, e3, b])
  | inr hg =>
  obtain ⟨s, k, hs1, hk⟩ := hb
  obtain ⟨s', k', hs1', hk'⟩ := hg
  have hss := sq_one hs1
  have hss' := sq_one hs1'
  -- units of `Q`, `R` agree up to sign
  have hu : (e2'*e3*(s*s')) * (e2*e3'*(s*s')) = 1 :=
    (lc2 (e2*e2'*(e3*e3')*(s'*s')) (e2*e2'*(e3*e3')) hss hss' (by cring [e2, e2', e3, e3', s, s'])
      : _ = e2*e2'*(e3*e3')).trans (by rw [he2, he3]; cring [])
  have hsum : e1*(α*α*α) + e2*(β*β*β) + e3*(γ*γ*γ) = 0 := by rw [← h1, ← h2, ← h3]; exact hs
  have hu2 : 1 + e2'*e3*(s*s') = L*L*L*(-(e2'*s*(e1*(a*a*a) + e2*k + e3*k'))) := by
    have hsum' := hsum
    rw [hk, hk', ha] at hsum'
    exact lc3 (e2'*s) (-(s*s)) (-1) hsum' he2 hss (by cring [a, e1, e2, e2', e3, s, s', k, k'])
  have hu3 := unit_res hu hu2
  have he3 : e3 = e2 * (-(s*s')) := by
    have : e3 * (s*s'*(s*s')) = e3 := by
      exact lc2 (e3*(s'*s')) e3 hss hss' (by cring [e3, s, s'])
    exact lc3 (e2*(s*s')) (-1) (-(e3*(s*s'*(s*s')))) hu3 this he2 (by cring [e2, e2', e3, s, s'])
  have ht : (-(s*s'))*(-(s*s')) = 1 := lc2 (s'*s') 1 hss hss' (by cring [s, s'])
  generalize -(s*s') = t at he3 ht
  -- `R = e2 (tγ)³`
  have h3' : R = e2 * (t*γ*(t*γ)*(t*γ)) := by
    rw [h3, he3]; exact lc (-(e2*t*(γ*γ*γ))) ht (by cring [e2, t, γ])
  have hα0 : α ≠ 0 := by
    rw [h1] at hP0; exact ne_right (ne_right hP0)
  -- size of `α`
  have hdiv : α*α*α*(e'*e1*(β*β*β)*e2*(γ*γ*γ)*e3) = w*w*w := by
    rw [h1, h2, h3] at h
    exact lc2 e' (w*w*w) h he (by cring [α, β, γ, w, e, e', e1, e2, e3])
  obtain ⟨m, hm⟩ := dvd_cube hα0 hdiv
  have hm0 : m ≠ 0 := by rw [hm] at hw; exact ne_right hw
  have hle : nrm α < nrm w + 1 := by
    rw [hm, nrm_mul]
    exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ (nrm_pos hm0))
  -- the new solution
  refine ih β (t*γ) α a (e2'*e1) (e2*e1') hle ?_ ?_ ?_ ha hα0
  · exact lc2 (e1*e1') 1 he2 he1 (by cring [e1, e1', e2, e2'])
  · have hs' : P = -Q - R := lc 1 hs (by cring [P, Q, R])
    rw [hs', h2, h3'] at huv
    exact ⟨(v-u)*e2*(β*β), -(u*e2*(t*γ*(t*γ))), lc 1 huv (by cring [u, v, e2, β, t, γ])⟩
  · rw [h1, h2, h3'] at hs
    exact lc2 e2' (-(β*β*β + t*γ*(t*γ)*(t*γ))) hs he2 (by cring [e1, e2, e2', α, β, t, γ])

theorem descent : ∀ n, IH n
  | 0 => fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | n+1 => by
    intro x y z z' e e' hn he hc h hz hz0
    have hz0' : z' ≠ 0 := by rw [hz] at hz0; exact ne_right hz0
    have ih : IH (nrm z' + 1) := by
      intro x1 y1 z1 z1' f f' hlt
      refine descent n x1 y1 z1 z1' f f' ?_
      have h1 : nrm z = 3 * nrm z' := by rw [hz]; exact nrm_mul L z'
      have h2 := nrm_pos hz0'
      refine Nat.lt_of_lt_of_le hlt (Nat.le_trans ?_ (Nat.le_of_lt_succ hn))
      rw [h1, Nat.succ_mul]
      refine Nat.add_comm _ _ ▸ Nat.add_le_add_right (Nat.le_trans h2 ?_) _
      exact Nat.le_mul_of_pos_left _ (by decide)
    obtain ⟨k1, hk1⟩ := fermat x
    obtain ⟨k2, hk2⟩ := fermat y
    -- `x + y = L * A`
    have hA : ∃ A, x + y = L * A := by
      refine ⟨-k1 - k2 - e*L*L*(z'*z'*z'), ?_⟩
      rw [hk1, hk2, hz] at h
      exact lc 1 h (by cring [x, y, k1, k2, e, z'])
    obtain ⟨A, hA⟩ := hA
    have hx : x = L * A - y := lc 1 hA (by cring [x, y, A])
    subst hx
    obtain ⟨u, v, huv⟩ := hc
    have hsum : A + (W*A - W*y) + (W*W*A + W*y) = 0 := by cring [A, y]
    have hcop : Cop A (W*A - W*y) := ⟨u*(L-1) + v, (u-v)*(W*W), lc 1 huv (by cring [u, v, A, y])⟩
    have hprod : A * (W*A - W*y) * (W*W*A + W*y) = (-e) * (z'*z'*z') := by
      have hL : L*L*L ≠ 0 := fun h => absurd (congrArg nrm h) (by decide)
      rw [hz] at h
      exact cancel hL (lc 1 h (by cring [A, y, e, z']))
    have hne : (-e) * (-e') = 1 := lc 1 he (by cring [e, e'])
    have caseA : ∀ a, A = L * a → False := fun a ha =>
      fin hsum hcop ha hne hz0' hprod ih
    have caseB : ∀ a, W*A - W*y = L * a → False := fun a ha => by
      obtain ⟨p, q, hpq⟩ := hcop
      exact fin (P := W*A - W*y) (Q := A) (R := W*W*A + W*y) (by cring [A, y])
        ⟨q, p, lc 1 hpq (by cring [p, q, A, y])⟩ ha hne hz0'
        (lc 1 hprod (by cring [A, y, e, z'])) ih
    have caseC : ∀ a, W*W*A + W*y = L * a → False := fun a ha => by
      obtain ⟨p, q, hpq⟩ := hcop
      exact fin (P := W*W*A + W*y) (Q := A) (R := W*A - W*y) (by cring [A, y])
        ⟨-q, p - q, lc 1 hpq (by cring [p, q, A, y])⟩ ha hne hz0'
        (lc 1 hprod (by cring [A, y, e, z'])) ih
    obtain ⟨a, ha⟩ := res A
    obtain ⟨b, hb⟩ := res y
    rcases ha with ha | ha | ha
    · exact caseA a ha
    · rcases hb with hb | hb | hb
      · exact L_unit (k := u*(A - b) + v*b) (lc2 1 (u - v) huv hb (by cring [u, v, A, y, b]))
      · exact caseB (W*(a-b)) (by rw [ha, hb]; cring [a, b])
      · exact caseC (-W + W*W*a + W*b) (by rw [ha, hb]; cring [a, b])
    · rcases hb with hb | hb | hb
      · exact L_unit (k := u*(A - b) + v*b) (lc2 1 (u - v) huv hb (by cring [u, v, A, y, b]))
      · exact caseC (W + W*W*a + W*b) (by rw [ha, hb]; cring [a, b])
      · exact caseB (W*(a-b)) (by rw [ha, hb]; cring [a, b])

theorem main_cop {x y z : Eis} (hc : Cop x y) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : x*x*x + y*y*y + z*z*z = 0) : False := by
  obtain ⟨u, v, huv⟩ := hc
  have h11 : (1:Eis) * 1 = 1 := by cring []
  have hcube : (u*x+v*y)*(u*x+v*y)*(u*x+v*y) = 1 := by rw [huv]; cring []
  cases cube_res z with
  | inl hz' =>
    obtain ⟨z', hz'⟩ := hz'
    exact descent _ x y z z' 1 1 (Nat.lt_succ_self _) h11 ⟨u, v, huv⟩
      (lc 1 h (by cring [x, y, z])) hz' hz
  | inr h3 =>
  cases cube_res x with
  | inl hx' =>
    obtain ⟨x', hx'⟩ := hx'
    refine descent _ y z x x' 1 1 (Nat.lt_succ_self _) h11 ?_ (lc 1 h (by cring [x, y, z])) hx' hx
    exact ⟨v*v*v*y*y + 3*u*v*v*x*y + 3*u*u*v*x*x - u*u*u*y*y, -(u*u*u*z*z),
      lc2 1 (-(u*u*u)) hcube h (by cring [u, v, x, y, z])⟩
  | inr h1 =>
  cases cube_res y with
  | inl hy' =>
    obtain ⟨y', hy'⟩ := hy'
    refine descent _ x z y y' 1 1 (Nat.lt_succ_self _) h11 ?_ (lc 1 h (by cring [x, y, z])) hy' hy
    exact ⟨u*u*u*x*x + 3*u*u*v*x*y + 3*u*v*v*y*y - v*v*v*x*x, -(v*v*v*z*z),
      lc2 1 (-(v*v*v)) hcube h (by cring [u, v, x, y, z])⟩
  | inr h2 =>
  obtain ⟨s1, k1, e1, h1⟩ := h1
  obtain ⟨s2, k2, e2, h2⟩ := h2
  obtain ⟨s3, k3, e3, h3⟩ := h3
  rw [h1, h2, h3] at h
  have key : L*L*L*(-k1-k2-k3) = s1 + s2 + s3 := lc (-1) h (by cring [s1, s2, s3, k1, k2, k3])
  have key := (L3 _).symm.trans (congrArg nrm key)
  rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;> rcases e3 with rfl | rfl <;>
    exact nat_absurd key (by decide) (by decide)

theorem main {A B C : Eis} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (h : A*A*A + B*B*B + C*C*C = 0) : False := by
  obtain ⟨d, s, t, x, y, h1, h2, h3⟩ := bezout _ B (Nat.lt_succ_self _) A
  subst h1; subst h2
  have hd := ne_left hA
  have h4 : s * x + t * y = 1 := cancel hd (lc (-1) h3 (by cring [d, s, t, x, y]))
  obtain ⟨z, hz⟩ := dvd_cube (c := C) (w := -(x*x*x+y*y*y)) hd (lc (-1) h (by cring [d, x, y, C]))
  subst hz
  exact main_cop ⟨s, t, h4⟩ (ne_right hA) (ne_right hB) (ne_right hC)
    (cancel (mul_ne (mul_ne hd hd) hd) (lc 1 h (by cring [d, x, y, z])))

theorem ofNat_ne {a : Nat} (h : 0 < a) : (⟨Int.ofNat a, 0⟩ : Eis) ≠ 0 := fun k => by
  have : Int.ofNat a = Int.ofNat 0 := congrArg Eis.re k
  rw [ofNat_inj this] at h
  exact Nat.lt_irrefl _ h

end FLT3

set_option synthInstance.maxSize 512 in
theorem fermats_last_theorem_n_3 (a b c : Nat) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) : a ^ 3 + b ^ 3 ≠ c ^ 3 := by
  intro h
  have h : 1*a*a*a + 1*b*b*b = 1*c*c*c := h
  rw [Nat.one_mul, Nat.one_mul, Nat.one_mul] at h
  have h : Int.ofNat a * Int.ofNat a * Int.ofNat a + Int.ofNat b * Int.ofNat b * Int.ofNat b =
      Int.ofNat c * Int.ofNat c * Int.ofNat c := congrArg Int.ofNat h
  have hC : (-⟨Int.ofNat c, 0⟩ : FLT3.Eis) ≠ 0 := fun k =>
    FLT3.ofNat_ne hc (FLT3.lc (-1) k (by cring [(⟨Int.ofNat c, 0⟩ : FLT3.Eis)]))
  refine FLT3.main (FLT3.ofNat_ne ha) (FLT3.ofNat_ne hb) hC ?_
  generalize Int.ofNat a = x at h
  generalize Int.ofNat b = y at h
  generalize Int.ofNat c = z at h
  refine FLT3.Eis.ext' ?_ ?_
  · show (x*x-0*0)*x-(x*0+0*x-0*0)*0 + ((y*y-0*0)*y-(y*0+0*y-0*0)*0)
      + ((-z*-z-(-0)*(-0))*(-z)-(-z*(-0)+(-0)*(-z)-(-0)*(-0))*(-0)) = 0
    exact FLT3.lc 1 h (by cring [x, y, z])
  · show (x*x-0*0)*0+(x*0+0*x-0*0)*x-(x*0+0*x-0*0)*0 + ((y*y-0*0)*0+(y*0+0*y-0*0)*y-(y*0+0*y-0*0)*0)
      + ((-z*-z-(-0)*(-0))*(-0)+(-z*(-0)+(-0)*(-z)-(-0)*(-0))*(-z)
        -(-z*(-0)+(-0)*(-z)-(-0)*(-0))*(-0)) = 0
    cring [x, y, z]

/-- info: 'fermats_last_theorem_n_3' does not depend on any axioms -/
#guard_msgs in
#print axioms fermats_last_theorem_n_3
