/-! Means of polynomials in independent random unknowns. Lean's own library has
no theory of measure. So a mean is any function that treats polynomials as every
mean does: it respects sums and factors, and the mean of a product of powers of
the unknowns is the product of their moments. -/
namespace Nietslov.Means
open Lean.Grind

/-- How one unknown is spread: normal, evenly between two ends, discrete with
exact weights, or only by the means of its first powers. -/
inductive Law where
  | normal (mean variance : Rat)
  | uniform (low high : Rat)
  | given (moments : List Rat)
  | discrete (pairs : List (Rat × Rat))

/-- The means of the k-th and of the next power of a normal unknown. -/
def pair (m v : Rat) : Nat → Rat × Rat
  | 0 => (1, m)
  | k + 1 => ((pair m v k).2, m * (pair m v k).2 + (k + 1 : Nat) * v * (pair m v k).1)

def discreteWeight : List (Rat × Rat) → Rat
  | [] => 0
  | (_, w) :: ps => w + discreteWeight ps

def discretePower (k : Nat) : List (Rat × Rat) → Rat
  | [] => 0
  | (x, w) :: ps => w * x ^ k + discretePower k ps

/-- The mean of the k-th power, if the law tells it. -/
def Law.moment : Law → Nat → Option Rat
  | normal m v, k => some (pair m v k).1
  | uniform a b, k => some ((b ^ (k + 1) - a ^ (k + 1)) / ((k + 1 : Nat) * (b - a)))
  | given l, k => l[k]?
  | discrete ps, k =>
    let total := discreteWeight ps
    match total.num with
    | 0 => none
    | _ => some (discretePower k ps / total)

/-- The mean of a product of powers. -/
def moments : List Law → List Nat → Option Rat
  | [], [] => some 1
  | l :: ls, k :: ks =>
    match l.moment k, moments ls ks with
    | some a, some b => some (a * b)
    | _, _ => none
  | _, _ => none

section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [IsCharP K 0]
attribute [local instance] Ring.intCast Semiring.natCast

/-- A rational number in a field that contains them. -/
def number (q : Rat) : K := (q.num : K) / (q.den : K)

/-- The product of the unknowns from the i-th on, with these exponents. -/
def power (x : Nat → K) : Nat → List Nat → K
  | _, [] => 1
  | i, k :: ks => x i ^ k * power x (i + 1) ks

inductive Polynomial : ((Nat → K) → K) → Prop
  | const (c : K) : Polynomial fun _ => c
  | unknown (i : Nat) : Polynomial fun x => x i
  | add {p q} : Polynomial p → Polynomial q → Polynomial fun x => p x + q x
  | mul {p q} : Polynomial p → Polynomial q → Polynomial fun x => p x * q x

/-- `E` takes the mean of a polynomial in independent unknowns with these laws. -/
structure Mean (laws : List Law) (E : ((Nat → K) → K) → K) : Prop where
  add {p q} : Polynomial p → Polynomial q → E (fun x => p x + q x) = E p + E q
  scale (c : K) {p} : Polynomial p → E (fun x => c * p x) = c * E p
  powers {k q} : moments laws k = some q → E (fun x => power x 0 k) = number q

theorem cast_ne {n : Nat} (h : n ≠ 0) : ((n : Nat) : K) ≠ 0 := fun e =>
  h (by have := (IsCharP.natCast_eq_zero_iff (α := K) 0 n).mp e; omega)

theorem number_eq (a : Int) {b : Nat} (hb : b ≠ 0) : (number (mkRat a b) : K) = (a : K) / (b : K) := by
  generalize hq : mkRat a b = q
  have e : q.num * b = a * q.den := (Rat.mkRat_eq_iff q.den_nz hb).mp ((Rat.mkRat_self q).trans hq.symm)
  have e := congrArg (fun z : Int => (z : K)) e
  simp only [Ring.intCast_mul, Ring.intCast_natCast] at e
  have := cast_ne (K := K) hb
  have := cast_ne (K := K) q.den_nz
  unfold number; grind

theorem number_add (p q : Rat) : (number (p + q) : K) = number p + number q := by
  rw [Rat.add_def', number_eq _ (Nat.mul_ne_zero p.den_nz q.den_nz)]
  have := cast_ne (K := K) p.den_nz
  have := cast_ne (K := K) q.den_nz
  simp only [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_natCast, Semiring.natCast_mul]
  unfold number; grind

theorem number_mul (p q : Rat) : (number (p * q) : K) = number p * number q := by
  rw [Rat.mul_def', number_eq _ (Nat.mul_ne_zero p.den_nz q.den_nz)]
  have := cast_ne (K := K) p.den_nz
  have := cast_ne (K := K) q.den_nz
  simp only [Ring.intCast_mul, Semiring.natCast_mul]
  unfold number; grind

theorem number_zero : (number 0 : K) = 0 := by
  show ((0 : Int) : K) / ((1 : Nat) : K) = 0
  grind

theorem power_polynomial : ∀ (k : List Nat) (i : Nat), Polynomial fun x : Nat → K => power x i k := by
  intro k
  induction k with
  | nil => intro i; exact .const 1
  | cons n k ih =>
    intro i
    refine .mul ?_ (ih _)
    induction n with
    | zero => simp only [Semiring.pow_zero]; exact .const 1
    | succ n h => simp only [Semiring.pow_succ]; exact .mul h (.unknown i)

/-- A fraction times the powers of the unknowns with these exponents. -/
structure Part where
  over : Int
  under : Nat
  powers : List Nat

def sum (x : Nat → K) : List Part → K
  | [] => 0
  | t :: l => (t.over : K) / (t.under : K) * power x 0 t.powers + sum x l

theorem sum_polynomial (l : List Part) : Polynomial fun x : Nat → K => sum x l := by
  induction l with
  | nil => exact .const 0
  | cons t l ih => exact .add (.mul (.const _) (power_polynomial _ _)) ih

def value (laws : List Law) : List Part → Option Rat
  | [] => some 0
  | t :: l =>
    match Nat.beq t.under 0, moments laws t.powers, value laws l with
    | false, some a, some b => some (mkRat t.over t.under * a + b)
    | _, _, _ => none

/-- The mean of a polynomial from the moments. -/
theorem mean_eq {laws : List Law} {E : ((Nat → K) → K) → K} (mean : Mean laws E) {f : (Nat → K) → K}
    {l : List Part} (reads : ∀ x, f x = sum x l) {a : Int} {b : Nat} (hb : b ≠ 0)
    (h : value laws l = some (mkRat a b)) : E f = (a : K) / (b : K) := by
  rw [show f = fun x => sum x l from funext reads, ← number_eq a hb]
  generalize mkRat a b = q at h
  clear reads
  induction l generalizing q with
  | nil =>
    cases h
    have := mean.scale 0 (.const (0 : K))
    have z : (fun _ : Nat → K => (0 : K) * 0) = fun _ => 0 := by funext; grind
    show E (fun _ => 0) = number 0
    rw [z] at this; rw [this, number_zero]; grind
  | cons t l ih =>
    unfold value at h; split at h
    next under powers rest =>
      cases h
      show E (fun x => (t.over : K) / (t.under : K) * power x 0 t.powers + sum x l) = _
      rw [mean.add (.mul (.const _) (power_polynomial _ _)) (sum_polynomial l),
        mean.scale _ (power_polynomial _ _), mean.powers powers, ih _ rest, number_add, number_mul,
        number_eq _ (Nat.ne_of_beq_eq_false under)]
    next => cases h
end
end Nietslov.Means
