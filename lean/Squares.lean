import Std
set_option linter.unusedSectionVars false

/- Bounds on polynomials by sums of squares. An identity between a bound and
products that cannot be negative is checked by evaluation. -/
namespace Nietslov.Squares
open Lean.Grind Lean.Grind.CommRing

/-- An expression as a question states it. The divisor of `over` is n + 1. -/
inductive Tree where
  | num (n : Int)
  | var (i : Nat)
  | add (a b : Tree)
  | sub (a b : Tree)
  | mul (a b : Tree)
  | over (a : Tree) (n : Nat)
  | pow (a : Tree) (k : Nat)

/-- Another expression for one unknown. -/
def Tree.put (i : Nat) (x : Tree) : Tree → Tree
  | .num n => .num n
  | .var j => cond (Nat.beq i j) x (.var j)
  | .add a b => .add (.put i x a) (.put i x b)
  | .sub a b => .sub (.put i x a) (.put i x b)
  | .mul a b => .mul (.put i x a) (.put i x b)
  | .over a n => .over (.put i x a) n
  | .pow a k => .pow (.put i x a) k

def Tree.after (t : Tree) (l : List (Nat × Tree)) : Tree := l.foldl (fun t x => .put x.1 x.2 t) t
/-- An expression for every unknown. -/
def Tree.at (f : Nat → Tree) : Tree → Tree
  | .num n => .num n
  | .var i => f i
  | .add a b => .add (a.at f) (b.at f)
  | .sub a b => .sub (a.at f) (b.at f)
  | .mul a b => .mul (a.at f) (b.at f)
  | .over a n => .over (a.at f) n
  | .pow a k => .pow (a.at f) k

/-- A polynomial with these coefficients. -/
def series (p : List Tree) (x : Tree) : Tree := p.foldr (fun c s => .add c (.mul x s)) (.num 0)

/-- A positive whole number, and the expression times this number. -/
def Tree.by : Tree → Nat
  | .num _ | .var _ => 1
  | .add a b | .sub a b => a.by.lcm b.by
  | .mul a b => a.by * b.by
  | .over a n => a.by * (n + 1)
  | .pow a k => a.by ^ k

def times (n : Nat) (e : Expr) : Expr := cond (Nat.beq n 1) e (.mul (.num n) e)

def Tree.whole : Tree → Expr
  | .num n => .num n
  | .var i => .var i
  | .add a b => .add (times (a.by.lcm b.by / a.by) a.whole) (times (a.by.lcm b.by / b.by) b.whole)
  | .sub a b => .sub (times (a.by.lcm b.by / a.by) a.whole) (times (a.by.lcm b.by / b.by) b.whole)
  | .mul a b => .mul a.whole b.whole
  | .over a _ => a.whole
  | .pow a k => .pow a.whole k

/-- Coefficients, and powers of the unknowns. -/
abbrev Terms := List (Int × List (Nat × Nat))

def monomial (t : Int × List (Nat × Nat)) : Expr :=
  t.2.foldr (fun x e => .mul (.pow (.var x.1) x.2) e) (.num t.1)
def poly (p : Terms) : Expr := p.foldr (fun t e => .add (monomial t) e) (.num 0)
def product (r : List Expr) (l : List Nat) : Expr :=
  l.foldr (fun i e => .mul (r.getD i (.num 0)) e) (.num 1)

/-- Multiples of a square times rows. -/
def squares (r : List Expr) (l : List (Nat × List Nat × Terms)) : Expr :=
  l.foldr (fun t e => .add (.mul (.mul (.num t.1) (.pow (poly t.2.2) 2)) (product r t.2.1)) e) (.num 0)
/-- Multiples of an equation, with further equations as factors. -/
def zeros (r : List Expr) (l : List (Nat × List Nat × Terms)) : Expr :=
  l.foldr (fun t e => .add (.mul (.mul (poly t.2.2) (product r t.2.1)) (r.getD t.1 (.num 0))) e) (.num 0)

def same : PPoly → PPoly → Bool
  | .num a, .num b => decide (a = b)
  | .add k d v p, .add l e w q => decide (k = l) && (Nat.beq d e && (Nat.beq v w && same p q))
  | _, _ => false

/-- Equal polynomials of a degree below B. -/
noncomputable def equal (B : Nat) (a b : Expr) : Bool :=
  Expr.degOk_k B a b && same (a.toPPX_k B true) (b.toPPX_k B true)

noncomputable def check (least zero : List Tree) (d : Tree) (B n : Nat) (s m : List (Nat × List Nat × Terms)) : Bool :=
  equal B (.mul (.num (n + 1 : Nat)) d.whole)
    (.add (squares (least.map Tree.whole) s) (zeros (zero.map Tree.whole) m))

def All {α : Type} (p : α → Prop) : List α → Prop
  | [] => True
  | x :: l => p x ∧ All p l
theorem no_rows {α : Type} {p : α → Prop} : All p [] := trivial
theorem row {α : Type} {p : α → Prop} {x l} (h : p x) (t : All p l) : All p (x :: l) := ⟨h, t⟩

theorem All.get {α : Type} {p : α → Prop} {z : α} (h : p z) : (l : List α) → All p l → (i : Nat) → p (l.getD i z)
  | [], _, i => by simpa using h
  | x :: l, t, 0 => by simpa using t.1
  | x :: l, t, i + 1 => by simpa using All.get h l t.2 i
theorem All.map {α β : Type} {p : α → Prop} {q : β → Prop} {f : α → β} (h : ∀ a, p a → q (f a)) :
    (l : List α) → All p l → All q (l.map f)
  | [], _ => trivial
  | _ :: l, t => ⟨h _ t.1, All.map h l t.2⟩

theorem same_eq : (p q : PPoly) → same p q = true → p = q
  | .num a, .num b, h => by simp only [same, decide_eq_true_eq] at h; rw [h]
  | .add k d v p, .add l e w q, h => by
      simp only [same, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1, Nat.eq_of_beq_eq_true h.2.1, Nat.eq_of_beq_eq_true h.2.2.1, same_eq p q h.2.2.2]
  | .num _, .add .., h => by simp [same] at h
  | .add .., .num _, h => by simp [same] at h

section
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Lean.Grind.Field K]

/-- The values of the unknowns, by their numbers. -/
noncomputable def values (c : Context K) : Nat → K := Var.denote c
noncomputable def run (c : Nat → K) (e : Expr) : K := e.denoteF c

noncomputable def Tree.val (c : Nat → K) : Tree → K
  | .num n => denoteInt n
  | .var i => c i
  | .add a b => a.val c + b.val c
  | .sub a b => a.val c - b.val c
  | .mul a b => a.val c * b.val c
  | .over a n => a.val c / OfNat.ofNat (n + 1)
  | .pow a k => a.val c ^ k

theorem at_val (f : Nat → Tree) (c : Nat → K) : (t : Tree) → (t.at f).val c = t.val fun v => (f v).val c
  | .num _ | .var _ => rfl
  | .add a b => by show (a.at f).val c + (b.at f).val c = _; rw [at_val f c a, at_val f c b]; rfl
  | .sub a b => by show (a.at f).val c - (b.at f).val c = _; rw [at_val f c a, at_val f c b]; rfl
  | .mul a b => by show (a.at f).val c * (b.at f).val c = _; rw [at_val f c a, at_val f c b]; rfl
  | .over a n => by show (a.at f).val c / OfNat.ofNat (n + 1) = _; rw [at_val f c a]; rfl
  | .pow a k => by show (a.at f).val c ^ k = _; rw [at_val f c a]; rfl

/-- The value of a polynomial with these coefficients. -/
def value (p : List K) (x : K) : K := p.foldr (fun c s => c + x * s) 0

theorem equal_eq (c : Nat → K) {B : Nat} {a b : Expr} (h : equal B a b = true) : run c a = run c b := by
  simp only [equal, Bool.and_eq_true] at h
  have hB := Expr.of_degOk_k h.1
  rw [run, run, ← Expr.denote_toPPX_k c B hB.1 true a hB.2.1, ← Expr.denote_toPPX_k c B hB.1 true b hB.2.2, same_eq _ _ h.2]

theorem number (c : Nat → K) (n : Nat) : run c (Expr.num n) = (n : K) := by
  show denoteInt (n : Int) = (n : K)
  rw [denoteInt_eq, Ring.intCast_natCast]

theorem run_zero (c : Nat → K) : run c (.num 0) = 0 := (number c 0).trans Semiring.natCast_zero

theorem times_eq (c : Nat → K) (n : Nat) (e : Expr) : run c (times n e) = (n : K) * run c e := by
  unfold times
  cases h : Nat.beq n 1
  · show run c (Expr.num n) * run c e = _
    rw [number]
  · cases Nat.eq_of_beq_eq_true h
    show run c e = ((1 : Nat) : K) * run c e
    rw [Semiring.natCast_one, Semiring.one_mul]

theorem common (c : Nat → K) {t : Tree} {n : Nat} (h : t.by ∣ n) (e : run c t.whole = (t.by : K) * t.val c) :
    run c (times (n / t.by) t.whole) = (n : K) * t.val c := by
  rw [times_eq, e, ← Semiring.mul_assoc, ← Semiring.natCast_mul, Nat.div_mul_cancel h]

theorem Tree.clear [IsCharP K 0] (c : Nat → K) : (t : Tree) → run c t.whole = (t.by : K) * t.val c
  | .num n => by show _ = ((1 : Nat) : K) * _; rw [Semiring.natCast_one, Semiring.one_mul]; rfl
  | .var i => by show _ = ((1 : Nat) : K) * _; rw [Semiring.natCast_one, Semiring.one_mul]; rfl
  | .add a b => by
      show run c (times (a.by.lcm b.by / a.by) a.whole) + run c (times (a.by.lcm b.by / b.by) b.whole)
        = ((a.by.lcm b.by : Nat) : K) * (a.val c + b.val c)
      rw [common c (Nat.dvd_lcm_left ..) (a.clear c), common c (Nat.dvd_lcm_right ..) (b.clear c)]; grind
  | .sub a b => by
      show run c (times (a.by.lcm b.by / a.by) a.whole) - run c (times (a.by.lcm b.by / b.by) b.whole)
        = ((a.by.lcm b.by : Nat) : K) * (a.val c - b.val c)
      rw [common c (Nat.dvd_lcm_left ..) (a.clear c), common c (Nat.dvd_lcm_right ..) (b.clear c)]; grind
  | .mul a b => by
      show run c a.whole * run c b.whole = ((a.by * b.by : Nat) : K) * (a.val c * b.val c)
      rw [a.clear c, b.clear c, Semiring.natCast_mul]; grind
  | .over a n => by
      show run c a.whole = ((a.by * (n + 1) : Nat) : K) * (a.val c / OfNat.ofNat (n + 1))
      have h : (OfNat.ofNat (n + 1) : K) = ((n + 1 : Nat) : K) := Semiring.ofNat_eq_natCast (n + 1)
      have hn : ((n + 1 : Nat) : K) ≠ 0 := by
        intro h
        have := (IsCharP.natCast_eq_zero_iff (α := K) 0 (n + 1)).mp h
        omega
      rw [a.clear c, Semiring.natCast_mul, h]; grind
  | .pow a k => by
      show run c a.whole ^ k = ((a.by ^ k : Nat) : K) * a.val c ^ k
      rw [a.clear c, Semiring.natCast_pow, CommSemiring.mul_pow]

theorem zeros_eq (c : Nat → K) (r : List Expr) (h : All (fun e => run c e = 0) r) :
    (l : List (Nat × List Nat × Terms)) → run c (zeros r l) = 0
  | [] => rfl
  | t :: l => by
      have h1 : run c (r.getD t.1 (.num 0)) = 0 := All.get (p := fun e => run c e = 0) rfl r h t.1
      show run c (poly t.2.2) * run c (product r t.2.1) * run c (r.getD t.1 (.num 0)) + run c (zeros r l) = 0
      rw [h1, zeros_eq c r h l]; grind

theorem Tree.by_pos : (t : Tree) → 0 < t.by
  | .num _ | .var _ => Nat.one_pos
  | .add a b | .sub a b => Nat.lcm_pos a.by_pos b.by_pos
  | .mul a b => Nat.mul_pos a.by_pos b.by_pos
  | .over a n => Nat.mul_pos a.by_pos (Nat.succ_pos n)
  | .pow a _ => Nat.pow_pos a.by_pos

variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem number_nonneg (c : Nat → K) (n : Nat) : 0 ≤ run c (Expr.num n) := by
  rw [number]; exact OrderedRing.natCast_nonneg

theorem product_nonneg (c : Nat → K) (r : List Expr) (h : All (fun e => 0 ≤ run c e) r) :
    (l : List Nat) → 0 ≤ run c (product r l)
  | [] => number_nonneg c 1
  | i :: l => OrderedRing.mul_nonneg (All.get (p := fun e => 0 ≤ run c e) (number_nonneg c 0) r h i) (product_nonneg c r h l)

theorem squares_nonneg (c : Nat → K) (r : List Expr) (h : All (fun e => 0 ≤ run c e) r) :
    (l : List (Nat × List Nat × Terms)) → 0 ≤ run c (squares r l)
  | [] => number_nonneg c 0
  | t :: l => by
      have h1 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (number_nonneg c t.1)
        (OrderedRing.sq_nonneg (a := run c (poly t.2.2)))) (product_nonneg c r h t.2.1)
      have h2 := squares_nonneg c r h l
      show 0 ≤ run c (Expr.num t.1) * run c (poly t.2.2) ^ 2 * run c (product r t.2.1) + run c (squares r l)
      grind

/-- The identity (n + 1) d = squares + zeros shows that d is not negative. -/
theorem bound [IsCharP K 0] (c : Nat → K) (least zero : List Tree) (d : Tree) (B n : Nat) (s m : List (Nat × List Nat × Terms))
    (h : check least zero d B n s m = true) (hl : All (fun t => 0 ≤ t.val c) least) (hz : All (fun t => t.val c = 0) zero) :
    0 ≤ d.val c := by
  have h1 : run c (Expr.num (n + 1 : Nat)) * run c d.whole
    = run c (squares (least.map Tree.whole) s) + run c (zeros (zero.map Tree.whole) m) := equal_eq c h
  have h2 : All (fun e => run c e = 0) (zero.map Tree.whole) :=
    All.map (p := fun t => t.val c = 0) (fun t ht => by rw [t.clear c, ht, Semiring.mul_zero]) zero hz
  have h3 : All (fun e => 0 ≤ run c e) (least.map Tree.whole) :=
    All.map (p := fun t => 0 ≤ t.val c) (fun t ht => by
      rw [t.clear c]; exact OrderedRing.mul_nonneg OrderedRing.natCast_nonneg ht) least hl
  have h4 := squares_nonneg c _ h3 s
  rw [zeros_eq c _ h2 m, number, d.clear c] at h1
  have h5 := OrderedRing.pos_natCast_of_pos (R := K) (n + 1) (Nat.succ_pos n)
  have h6 := OrderedRing.pos_natCast_of_pos (R := K) d.by d.by_pos
  have h7 := OrderedRing.mul_pos h5 h6
  by_cases hd : 0 ≤ d.val c
  · exact hd
  · have := OrderedRing.mul_pos h7 (b := - d.val c) (by grind)
    grind

theorem both {a : K} (h : 0 ≤ a) (g : 0 ≤ 0 - a) : a = 0 := by grind

/-- With zeros alone the value is zero. -/
theorem vanish [IsCharP K 0] (c : Nat → K) (zero : List Tree) (d : Tree) (B n : Nat) (m : List (Nat × List Nat × Terms))
    (h : check [] zero d B n [] m = true) (hz : All (fun t => t.val c = 0) zero) : d.val c = 0 := by
  have h1 : run c (Expr.num (n + 1 : Nat)) * run c d.whole
    = run c (Expr.num (0 : Nat)) + run c (zeros (zero.map Tree.whole) m) := equal_eq c h
  have h2 : All (fun e => run c e = 0) (zero.map Tree.whole) :=
    All.map (p := fun t => t.val c = 0) (fun t ht => by rw [t.clear c, ht, Semiring.mul_zero]) zero hz
  rw [zeros_eq c _ h2 m, number, number, d.clear c, Semiring.natCast_zero] at h1
  have h5 := OrderedRing.pos_natCast_of_pos (R := K) (n + 1) (Nat.succ_pos n)
  have h6 := OrderedRing.pos_natCast_of_pos (R := K) d.by d.by_pos
  have h7 : ((n + 1 : Nat) : K) * ((d.by : K) * d.val c) = 0 := by rw [h1]; grind
  rcases Field.of_mul_eq_zero h7 with e | e
  · grind
  · rcases Field.of_mul_eq_zero e with e | e
    · grind
    · exact e

/-- A number whose square is not positive is zero. -/
theorem flat {c : Nat → K} {t : Tree} (h : 0 ≤ (Tree.sub (.num 0) (.mul t t)).val c) : t.val c = 0 := by
  have h1 : 0 ≤ (Tree.num 0).val c - t.val c * t.val c := h
  have h2 : (Tree.num 0).val c = (0 : K) := run_zero c
  have h3 := OrderedRing.sq_nonneg (a := t.val c)
  have h4 : t.val c * t.val c = 0 := by grind
  rcases Field.of_mul_eq_zero h4 with e | e <;> exact e

/-- Powers of numbers that are not negative grow with them. -/
theorem rises {a b : K} (ha : 0 ≤ a) (h : a < b) : (k : Nat) → 0 ≤ a ^ k ∧ a ^ (k + 1) < b ^ (k + 1)
  | 0 => by
      have : (0 : K) < 1 := OrderedRing.zero_lt_one
      constructor <;> grind
  | k + 1 => by
      have ⟨h1, h2⟩ := rises ha h k
      have h3 : 0 ≤ a ^ (k + 1) := by rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg h1 ha
      have h4 := OrderedRing.mul_pos (a := b ^ (k + 1) - a ^ (k + 1)) (b := b) (by grind) (by grind)
      have h5 := OrderedRing.mul_nonneg h3 (b := b - a) (by grind)
      refine ⟨h3, ?_⟩
      rw [Semiring.pow_succ a, Semiring.pow_succ b]
      grind

/-- A number that is not negative is at least any number whose power is no larger. -/
theorem above {c : Nat → K} {a b : Tree} {k : Nat} (ha : 0 ≤ a.val c)
    (h : 0 ≤ (Tree.sub (.pow a (k + 1)) (.pow b (k + 1))).val c) : 0 ≤ (Tree.sub a b).val c := by
  have h1 : 0 ≤ a.val c ^ (k + 1) - b.val c ^ (k + 1) := h
  show 0 ≤ a.val c - b.val c
  by_cases h2 : a.val c < b.val c
  · have := (rises ha h2 k).2
    grind
  · grind

theorem shift (x a : K) : ∃ w : K, x = w + a := ⟨x - a, by grind⟩

/- Signs, and quotients as products with inverses. -/
theorem undone {d : K} (h : d ≠ 0) : ∃ u : K, u * d = 1 := ⟨1 / d, by grind⟩
theorem inverse {d u : K} (h : u * d = 1) (a : K) : a / d = a * u := by grind
theorem inverses {a b u v : K} (h : u * a = 1) (g : v * b = 1) : u * v * (a * b) = 1 := by grind
theorem powered {a u : K} (h : u * a = 1) (k : Nat) : u ^ k * a ^ k = 1 := by
  rw [← CommSemiring.mul_pow, h, Semiring.one_pow]
theorem high {a : K} (h : 0 < a) : a ≠ 0 := by grind
theorem low {a : K} (h : 0 < 0 - a) : a ≠ 0 := by grind
theorem mul_pos {a b : K} (h : 0 < a) (g : 0 < b) : 0 < a * b := OrderedRing.mul_pos h g
theorem pow_pos {a : K} (h : 0 < a) : (n : Nat) → 0 < a ^ n
  | 0 => by rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
  | n + 1 => by rw [Semiring.pow_succ]; exact OrderedRing.mul_pos (pow_pos h n) h
theorem undone_pos {d u : K} (h : u * d = 1) (g : 0 < d) : 0 < u := by
  rcases Std.lt_trichotomy u 0 with p | p | p
  · have := mul_pos (show 0 < -u by grind) g
    grind
  · grind
  · exact p
theorem undone_neg {d u : K} (h : u * d = 1) (g : 0 < 0 - d) : 0 < 0 - u :=
  undone_pos (show (0 - u) * (0 - d) = 1 by grind) g
theorem denote_pos (n : Nat) : (0 : K) < denoteInt ((n + 1 : Nat) : Int) := by
  rw [denoteInt_eq, Ring.intCast_natCast]
  exact OrderedRing.pos_natCast_of_pos (R := K) _ (Nat.succ_pos n)
theorem one_pos {c : Nat → K} : 0 < (Tree.num 1).val c := denote_pos 0
theorem gap {a b : K} (h : a ≤ b) : 0 ≤ b - a := by grind
theorem wide {a b : K} (h : a < b) : 0 ≤ b - a := by grind
theorem level {a b : K} (h : a = b) : a - b = 0 := by grind
theorem apart {a b : K} (h : a ≠ b) : b - a ≠ 0 := by grind
theorem rise {a b : K} (h : a < b) : 0 < b - a := by grind
theorem back {a b c : K} (e : a = b) (h : 0 ≤ a - c) : 0 ≤ b - c := e ▸ h
theorem still {a b c : K} (e : a = b) (h : a - c = 0) : b - c = 0 := e ▸ h
theorem impossible {c : Nat → K} (h : 0 ≤ (Tree.sub (.num 0) (.num 1)).val c) : False := by
  have h1 : 0 ≤ (Tree.num 0).val c - (Tree.num 1).val c := h
  have h0 : (Tree.num 0).val c = (0 : K) := run_zero c
  have h2 : (Tree.num 1).val c = (1 : K) := (number c 1).trans Semiring.natCast_one
  have h3 : (0 : K) < 1 := OrderedRing.zero_lt_one
  grind
theorem undone_ratio [IsCharP K 0] {c : Nat → K} {r p : Tree} {num : Int} {den : Nat}
    (he : (Tree.sub (.mul (.over (.num num) den) p) r).val c = 0)
    (hr : r.val c ≠ 0) :
    ∃ u : K, u * p.val c = 1 := by
  have h1 : (Tree.over (.num num) den).val c * p.val c = r.val c := by
    have : (Tree.over (.num num) den).val c * p.val c - r.val c = 0 := he
    grind
  have hp : p.val c ≠ 0 := by
    intro h0
    rw [h0, Semiring.mul_zero] at h1
    exact hr h1.symm
  exact undone hp
theorem undone_pos_ratio [IsCharP K 0] {c : Nat → K} {r p : Tree} {num den : Nat}
    (he : (Tree.sub (.mul (.over (.num ((num + 1 : Nat) : Int)) den) p) r).val c = 0)
    (hr : 0 < r.val c) :
    ∃ u : K, u * p.val c = 1 ∧ 0 < u := by
  have h1 : (Tree.over (.num ((num + 1 : Nat) : Int)) den).val c * p.val c = r.val c := by
    have : (Tree.over (.num ((num + 1 : Nat) : Int)) den).val c * p.val c - r.val c = 0 := he
    grind
  have hnum : (0 : K) < (Tree.num ((num + 1 : Nat) : Int)).val c := denote_pos num
  have hden : (0 : K) < ((den + 1 : Nat) : K) := OrderedRing.pos_natCast_of_pos (R := K) _ (Nat.succ_pos den)
  have hq : (0 : K) < (Tree.over (.num ((num + 1 : Nat) : Int)) den).val c := by
    have hc : run c (Tree.num ((num + 1 : Nat) : Int)).whole = ((den + 1 : Nat) : K) * (Tree.over (.num ((num + 1 : Nat) : Int)) den).val c := by
      rw [← Nat.one_mul (den + 1)]; exact (Tree.over (.num ((num + 1 : Nat) : Int)) den).clear c
    have hval : run c (Tree.num ((num + 1 : Nat) : Int)).whole = (Tree.num ((num + 1 : Nat) : Int)).val c := by
      rw [(Tree.num _).clear c, Tree.by, Semiring.natCast_one, Semiring.one_mul]
    rw [hval] at hc
    by_cases hpos : 0 < (Tree.over (.num ((num + 1 : Nat) : Int)) den).val c
    · exact hpos
    · have := OrderedRing.mul_nonneg (Std.le_of_lt hden) (b := - (Tree.over (.num ((num + 1 : Nat) : Int)) den).val c) (by grind)
      grind
  have hp : 0 < p.val c := by
    by_cases hpos : 0 < p.val c
    · exact hpos
    · have := OrderedRing.mul_nonneg (Std.le_of_lt hq) (b := - p.val c) (by grind)
      grind
  obtain ⟨u, hu⟩ := undone (high hp)
  exact ⟨u, hu, undone_pos hu hp⟩

variable {c : Nat → K} {a b : Tree}
/-- A number is positive if some multiple is at least another positive number. -/
theorem more {n : Nat} (g : 0 ≤ (Tree.sub (.mul (.num n) b) a).val c) (h : 0 < a.val c) : 0 < b.val c := by
  have h1 : 0 ≤ run c (.num n) * b.val c - a.val c := g
  by_cases h2 : 0 < b.val c
  · exact h2
  · have := OrderedRing.mul_nonneg (number_nonneg c n) (b := - b.val c) (by grind)
    grind
theorem odd {a : K} : (k : Nat) → (0 - a) ^ (2 * k + 1) = 0 - a ^ (2 * k + 1)
  | 0 => by grind
  | k + 1 => by
      have := odd (a := a) k
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 from rfl, Semiring.pow_succ, Semiring.pow_succ, this,
        Semiring.pow_succ, Semiring.pow_succ]
      grind
/-- A factor has the sign that the other one and the product have, also under an odd power. -/
theorem factor {k : Nat} (h : 0 < a.val c) (g : 0 ≤ (Tree.mul a (.pow b (2 * k + 1))).val c) : 0 ≤ b.val c := by
  have g : 0 ≤ a.val c * b.val c ^ (2 * k + 1) := g
  by_cases h1 : 0 ≤ b.val c
  · exact h1
  · have h2 := mul_pos h (pow_pos (show 0 < 0 - b.val c by grind) (2 * k + 1))
    rw [odd k] at h2
    grind
theorem factor_more {k : Nat} (h : 0 ≤ a.val c) (g : 0 < (Tree.mul a (.pow b (2 * k + 1))).val c) : 0 < b.val c := by
  have g : 0 < a.val c * b.val c ^ (2 * k + 1) := g
  by_cases h1 : 0 < b.val c
  · exact h1
  · by_cases h2 : b.val c = 0
    · rw [h2, Semiring.pow_succ] at g
      grind
    · have h3 := OrderedRing.mul_nonneg h (Std.le_of_lt (pow_pos (show 0 < 0 - b.val c by grind) (2 * k + 1)))
      rw [odd k] at h3
      grind
theorem le (h : 0 ≤ (Tree.sub b a).val c) : a.val c ≤ b.val c := by
  have : 0 ≤ b.val c - a.val c := h
  grind
theorem eq (h : (Tree.sub a b).val c = 0) : a.val c = b.val c := by
  have : a.val c - b.val c = 0 := h
  grind
theorem lt [IsCharP K 0] {n : Nat} (h : 0 ≤ (Tree.sub (.sub b a) (.over (.num 1) n)).val c) : a.val c < b.val c := by
  have h1 : 0 ≤ b.val c - a.val c - (Tree.over (.num 1) n).val c := h
  have h2 : run c (Tree.num 1).whole = ((n + 1 : Nat) : K) * (Tree.over (.num 1) n).val c := by
    rw [← Nat.one_mul (n + 1)]; exact (Tree.over (.num 1) n).clear c
  have h3 : run c (Tree.num 1).whole = (1 : K) := (number c 1).trans Semiring.natCast_one
  have h4 := OrderedRing.pos_natCast_of_pos (R := K) (n + 1) (Nat.succ_pos n)
  rw [h3] at h2
  by_cases h5 : 0 < (Tree.over (.num 1) n).val c
  · grind
  · have := OrderedRing.mul_nonneg (Std.le_of_lt h4) (b := - (Tree.over (.num 1) n).val c) (by grind)
    have : (0 : K) < 1 := OrderedRing.zero_lt_one
    grind
end

/-- What a row says of its two sides. A strict one leaves a gap of 1 / (n + 1), and sides differ if
one of the two is smaller. -/
inductive Says where
  | le | eq | lt (n : Nat) | up (n : Nat) | down (n : Nat)
/-- A row of the question, and the identity that proves it for some values of the unknowns. -/
structure Fact where
  says : Says
  row : Tree
  size : Nat
  scale : Nat
  squares : List (Nat × List Nat × Terms)
  zeros : List (Nat × List Nat × Terms)

/-- What is not negative, or zero, if the row holds. -/
def Says.gap : Says → Tree → Tree
  | .lt n, t | .up n, t => .sub t (.over (.num 1) n)
  | .down n, .sub b a => .sub (.sub a b) (.over (.num 1) n)
  | _, t => t
noncomputable def Fact.known (p : Nat → Tree) (least zero : List Tree) (f : Fact) : Bool :=
  check least zero (f.says.gap (f.row.at p)) f.size f.scale (match f.says with | .eq => [] | _ => f.squares) f.zeros
/-- All of these, joined as a question joins its rows. -/
def Each {α : Type} (p : α → Prop) : List α → Prop
  | [] => True
  | [x] => p x
  | x :: y :: l => p x ∧ Each p (y :: l)
theorem each {α : Type} {p : α → Prop} : (l : List α) → (∀ x, x ∈ l → p x) → Each p l
  | [], _ => trivial
  | [x], h => h x (by simp)
  | x :: y :: l, h => ⟨h x (by simp), each (y :: l) fun z hz => h z (by simp [hz])⟩

section
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]

def Says.of (c : Nat → K) : Says → Tree → Prop
  | .le, .sub b a => a.val c ≤ b.val c
  | .eq, .sub a b => a.val c = b.val c
  | .lt _, .sub b a => a.val c < b.val c
  | .up _, .sub b a | .down _, .sub b a => a.val c ≠ b.val c
  | _, _ => True

variable [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] [IsCharP K 0]

theorem Says.hold {c : Nat → K} {says : Says} {t : Tree} (h : says = .eq → t.val c = 0) (g : says ≠ .eq → 0 ≤ (says.gap t).val c) : says.of c t := by
  cases t <;> first | cases says <;> trivial | skip
  cases says with
  | le => exact Squares.le (g (by simp))
  | eq => exact Squares.eq (h rfl)
  | lt n => exact Squares.lt (g (by simp))
  | up n => exact Std.ne_of_lt (Squares.lt (g (by simp)))
  | down n => exact (Std.ne_of_lt (Squares.lt (g (by simp)))).symm

theorem Fact.holds {c : Nat → K} {p : Nat → Tree} {least zero : List Tree} {f : Fact} (h : f.known p least zero = true)
    (hl : All (fun t => 0 ≤ t.val c) least) (hz : All (fun t => t.val c = 0) zero) : f.says.of c (f.row.at p) := by
  obtain ⟨says, t, B, n, s, m⟩ := f
  refine Says.hold (fun e => ?_) fun e => ?_
  · subst e; exact vanish c zero _ B n m h hz
  · refine bound c least zero _ B n s m ?_ hl hz
    cases says <;> first | exact h | exact absurd rfl e

/-- The rows of a question for these values. -/
theorem facts_hold (c : Nat → K) (p : Nat → Tree) (least zero : List Tree) (l : List Fact) (h : l.all (Fact.known p least zero) = true)
    (hl : All (fun t => 0 ≤ t.val c) least) (hz : All (fun t => t.val c = 0) zero) : Each (fun f => f.says.of c (f.row.at p)) l :=
  each l fun f hf => f.holds (List.all_eq_true.mp h f hf) hl hz
end
end Nietslov.Squares
