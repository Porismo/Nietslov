/- Points that are alike. A sum over all of their pairs is bounded by what
holds for each pair, and by sums that are not negative for any points. -/
namespace Nietslov.Squares
open Lean.Grind Lean.Grind.CommRing

section
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Lean.Grind.Field K]

theorem one_eq : (denoteInt 1 : K) = 1 := (number (fun _ => 0) 1).trans Semiring.natCast_one
theorem zero_eq : (denoteInt 0 : K) = 0 := run_zero fun _ => 0
theorem two_eq : (denoteInt 2 : K) = 2 := by
  have : (denoteInt ((2 : Nat) : Int) : K) = ((2 : Nat) : K) := by rw [denoteInt_eq, Ring.intCast_natCast]
  rw [show (denoteInt 2 : K) = denoteInt ((2 : Nat) : Int) from rfl, this, show (2 : Nat) = 1 + 1 from rfl, Semiring.natCast_add, Semiring.natCast_one]; grind

/-- The sum of the first n values. -/
def sum : Nat → (Nat → K) → K
  | 0, _ => 0
  | n + 1, f => sum n f + f n
/-- The sum over all j < i < n. -/
def pairs (n : Nat) (f : Nat → Nat → K) : K := sum n fun i => sum i (f i)
def dot (d : Nat) (x y : Nat → K) : K := sum d fun c => x c * y c
def norm2 (d : Nat) (x : Nat → K) : K := sum d fun c => x c ^ 2
def distance2 (d : Nat) (x y : Nat → K) : K := sum d fun c => (x c - y c) ^ 2

theorem sum_congr {f g : Nat → K} : (n : Nat) → (∀ i, i < n → f i = g i) → sum n f = sum n g
  | 0, _ => rfl
  | n + 1, h => by
      show sum n f + f n = sum n g + g n
      rw [sum_congr n fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]
theorem sum_zero : (n : Nat) → sum n (fun _ => (0 : K)) = 0
  | 0 => rfl
  | n + 1 => by show sum n _ + 0 = 0; rw [sum_zero n]; grind
theorem sum_add (f g : Nat → K) : (n : Nat) → sum n (fun i => f i + g i) = sum n f + sum n g
  | 0 => by show (0 : K) = 0 + 0; grind
  | n + 1 => by
      show sum n _ + (f n + g n) = sum n f + f n + (sum n g + g n)
      rw [sum_add f g n]; grind
theorem sum_mul (a : K) (f : Nat → K) : (n : Nat) → sum n (fun i => a * f i) = a * sum n f
  | 0 => by show (0 : K) = a * 0; grind
  | n + 1 => by
      show sum n _ + a * f n = a * (sum n f + f n)
      rw [sum_mul a f n]; grind
theorem sum_swap (f : Nat → Nat → K) (m : Nat) : (n : Nat) → sum n (fun i => sum m (f i)) = sum m fun j => sum n fun i => f i j
  | 0 => (sum_zero m).symm
  | n + 1 => by
      show sum n (fun i => sum m (f i)) + sum m (f n) = sum m fun j => sum n (fun i => f i j) + f n j
      rw [sum_swap f m n, sum_add]
theorem sum_const (a : K) : (n : Nat) → sum n (fun _ => a) = (n : K) * a
  | 0 => by show (0 : K) = _; rw [Semiring.natCast_zero]; grind
  | n + 1 => by show sum n _ + a = _; rw [sum_const a n, Semiring.natCast_succ]; grind

/-- All pairs of two of n, in both orders and with the equal ones. -/
theorem whole (f : Nat → Nat → K) : (n : Nat) →
    sum n (fun i => sum n (f i)) = sum n (fun i => f i i) + pairs n fun i j => f i j + f j i
  | 0 => by show (0 : K) = 0 + 0; grind
  | n + 1 => by
      show sum n (fun i => sum n (f i) + f i n) + (sum n (f n) + f n n)
        = sum n (fun i => f i i) + f n n + (pairs n (fun i j => f i j + f j i) + sum n fun j => f n j + f j n)
      have h := whole f n
      rw [sum_add, sum_add, h]; grind
theorem halves (a : Nat → K) : (n : Nat) → pairs (n + 1) (fun i j => a i + a j) = (n : K) * sum (n + 1) a
  | 0 => by show (0 : K) + 0 = ((0 : Nat) : K) * _; rw [Semiring.natCast_zero]; grind
  | n + 1 => by
      show pairs (n + 1) (fun i j => a i + a j) + sum (n + 1) (fun j => a (n + 1) + a j) = _ * (sum (n + 1) a + a (n + 1))
      rw [halves a n, sum_add, sum_const, Semiring.natCast_succ]; grind
theorem pairs_add (f g : Nat → Nat → K) (n : Nat) : pairs n (fun i j => f i j + g i j) = pairs n f + pairs n g := by
  show sum n (fun i => sum i fun j => f i j + g i j) = _
  rw [sum_congr n fun i _ => sum_add (f i) (g i) i]
  exact sum_add _ _ n
theorem pairs_mul (a : K) (f : Nat → Nat → K) (n : Nat) : pairs n (fun i j => a * f i j) = a * pairs n f := by
  show sum n (fun i => sum i fun j => a * f i j) = _
  rw [sum_congr n fun i _ => sum_mul a (f i) i]
  exact sum_mul _ _ n

variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem sum_nonneg {f : Nat → K} : (n : Nat) → (∀ i, i < n → 0 ≤ f i) → 0 ≤ sum n f
  | 0, _ => by show (0 : K) ≤ 0; grind
  | n + 1, h => by
      have h1 := sum_nonneg n fun i hi => h i (Nat.lt_succ_of_lt hi)
      have h2 := h n (Nat.lt_succ_self n)
      show 0 ≤ sum n f + f n
      grind
theorem pairs_nonneg {f : Nat → Nat → K} (n : Nat) (h : ∀ i, i < n → ∀ j, j < i → 0 ≤ f i j) : 0 ≤ pairs n f :=
  sum_nonneg n fun i hi => sum_nonneg i (h i hi)

/-- What holds for each pair holds for the sum. The part t may be negative for
a pair, but not for all pairs with the equal ones. -/
theorem typical {n : Nat} {t f : Nat → Nat → K} (h : 0 ≤ sum (n + 1) fun i => sum (n + 1) (t i))
    (g : ∀ i, i < n + 1 → ∀ j, j < i → 0 ≤ f i j - ((n : K) * (t i j + t j i) + (t i i + t j j))) : 0 ≤ pairs (n + 1) f := by
  have h1 := pairs_nonneg (n + 1) g
  have h2 : pairs (n + 1) f = pairs (n + 1) (fun i j => f i j - ((n : K) * (t i j + t j i) + (t i i + t j j)))
      + ((n : K) * pairs (n + 1) (fun i j => t i j + t j i) + pairs (n + 1) fun i j => t i i + t j j) := by
    rw [← pairs_mul, ← pairs_add, ← pairs_add]
    exact sum_congr _ fun i _ => sum_congr _ fun j _ => by grind
  have h3 := whole t (n + 1)
  have h4 := halves (fun i => t i i) n
  have h5 := OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg (R := K) (a := n)) h
  rw [h4] at h2
  rw [h3] at h5
  grind
end
end Nietslov.Squares
namespace Nietslov.Squares
open Lean.Grind Lean.Grind.CommRing

/- Zonal polynomials of two points with squared lengths r, s and dot product t.
Added up over all pairs of points with any weights they are not negative. -/

/-- The zonal polynomials k - 1 and k in d dimensions. -/
def zones (d : Nat) (r s t : Tree) : Nat → Tree × Tree
  | 0 => (.num 0, .num 1)
  | 1 => (.num 1, t)
  | k + 2 =>
    let p := zones d r s t (k + 1)
    (p.2, .over (.sub (.mul (.mul (.num (2 * k + d : Nat)) t) p.2) (.mul (.mul (.num (k + 1 : Nat)) (.mul r s)) p.1)) (k + d - 2))
def zone (d k : Nat) (r s t : Tree) : Tree := (zones d r s t k).2

/-- A share in the addition formula, as a fraction. -/
def share (e m l : Nat) : Nat → Nat × Nat
  | 0 => (1, 1)
  | i + 1 =>
    let p := share e m l i
    (p.1 * ((m - i) * (m + e + i - 2) * (e + 2 * i - 2)), p.2 * ((e + 2 * i - 1) * (l - i) * (l + e + i - 3)))
/-- The first l parts of zonal polynomial m in e dimensions, where the last
coordinates are unknowns 3 and 4 and the rest has the numbers 0, 1 and 2. -/
def parts (e m : Nat) : Nat → Tree
  | 0 => .num 0
  | l + 1 =>
    let w := share e m l l
    let half := fun r x : Nat => zone (e + 2 * l) (m - l) (.add (.var r) (.pow (.var x) 2)) (.num 1) (.var x)
    .add (parts e m l) (.mul (.over (.num w.1) (w.2 - 1)) (.mul (.mul (half 0 3) (half 1 4)) (zone (e - 1) l (.var 0) (.var 1) (.var 2))))
noncomputable def addition (e m : Nat) : Bool :=
  check [] [] (.sub (zone e m (.add (.var 0) (.pow (.var 3) 2)) (.add (.var 1) (.pow (.var 4) 2)) (.add (.var 2) (.mul (.var 3) (.var 4))))
    (parts e m (m + 1))) (2 * m + 2) 0 [] []

section
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Lean.Grind.Field K]

/-- The same for numbers. -/
noncomputable def zonals (d : Nat) (r s t : K) : Nat → K × K
  | 0 => (denoteInt 0, denoteInt 1)
  | 1 => (denoteInt 1, t)
  | k + 2 =>
    let p := zonals d r s t (k + 1)
    (p.2, (denoteInt (2 * k + d : Nat) * t * p.2 - denoteInt (k + 1 : Nat) * (r * s) * p.1) / OfNat.ofNat (k + d - 2 + 1))
noncomputable def zonal (d k : Nat) (r s t : K) : K := (zonals d r s t k).2

theorem zones_val (c : Nat → K) (d : Nat) (r s t : Tree) : (k : Nat) →
    ((zones d r s t k).1.val c, (zones d r s t k).2.val c) = zonals d (r.val c) (s.val c) (t.val c) k
  | 0 | 1 => rfl
  | k + 2 => by
      have h := zones_val c d r s t (k + 1)
      show ((zones d r s t (k + 1)).2.val c, (denoteInt (2 * k + d : Nat) * t.val c * (zones d r s t (k + 1)).2.val c
        - denoteInt (k + 1 : Nat) * (r.val c * s.val c) * (zones d r s t (k + 1)).1.val c) / OfNat.ofNat (k + d - 2 + 1)) = _
      rw [zonals, ← h]
theorem zone_val (c : Nat → K) (d k : Nat) (r s t : Tree) : (zone d k r s t).val c = zonal d k (r.val c) (s.val c) (t.val c) :=
  congrArg Prod.snd (zones_val c d r s t k)

variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

/-- For any points and weights the sum over all pairs is not negative. -/
def Positive (K : Type) [Lean.Grind.Field K] [LE K] (d k : Nat) : Prop := ∀ (n : Nat) (b : Nat → K) (x : Nat → Nat → K),
  0 ≤ sum n fun i => sum n fun j => b i * b j * zonal d k (norm2 d (x i)) (norm2 d (x j)) (dot d (x i) (x j))

/-- A sum of products is a square. -/
theorem square_nonneg (a : Nat → K) (n : Nat) : 0 ≤ sum n fun i => sum n fun j => a i * a j := by
  have h : (sum n fun i => sum n fun j => a i * a j) = sum n a * sum n a := by
    rw [sum_congr n fun i _ => (sum_mul (a i) a n).trans (CommSemiring.mul_comm _ _), sum_mul]
  rw [h]
  have := OrderedRing.sq_nonneg (a := sum n a)
  grind


/-- In the plane the parts are the real and the imaginary part of a power. -/
def plane (x : Nat → K) : Nat → K × K
  | 0 => (1, 0)
  | k + 1 => (x 0 * (plane x k).1 - x 1 * (plane x k).2, x 0 * (plane x k).2 + x 1 * (plane x k).1)

theorem plane_eq [IsCharP K 0] (x y : Nat → K) : (k : Nat) →
    zonal 2 k (norm2 2 x) (norm2 2 y) (dot 2 x y) = (plane x k).1 * (plane y k).1 + (plane x k).2 * (plane y k).2
  | 0 => by show denoteInt 1 = (1 : K) * 1 + 0 * 0; rw [one_eq]; grind
  | 1 => by
      show dot 2 x y = (x 0 * 1 - x 1 * 0) * (y 0 * 1 - y 1 * 0) + (x 0 * 0 + x 1 * 1) * (y 0 * 0 + y 1 * 1)
      show 0 + x 0 * y 0 + x 1 * y 1 = _
      grind
  | k + 2 => by
      have h1 := plane_eq x y k
      have h2 := plane_eq x y (k + 1)
      have h3 : (zonals 2 (norm2 2 x) (norm2 2 y) (dot 2 x y) (k + 1)).1 = zonal 2 k (norm2 2 x) (norm2 2 y) (dot 2 x y) := by
        cases k <;> rfl
      have h4 : (OfNat.ofNat (k + 2 - 2 + 1) : K) = ((k + 1 : Nat) : K) := Semiring.ofNat_eq_natCast (k + 1)
      have h5 : ((k + 1 : Nat) : K) ≠ 0 := by
        intro h
        have := (IsCharP.natCast_eq_zero_iff (α := K) 0 (k + 1)).mp h
        omega
      have h6 : (denoteInt ((2 * k + 2 : Nat) : Int) : K) = 2 * ((k + 1 : Nat) : K) := by
        rw [denoteInt_eq, Ring.intCast_natCast, show 2 * k + 2 = (k + 1) + (k + 1) by omega, Semiring.natCast_add]; grind
      have h7 : (denoteInt ((k + 1 : Nat) : Int) : K) = ((k + 1 : Nat) : K) := by rw [denoteInt_eq, Ring.intCast_natCast]
      have h8 : zonal 2 (k + 2) (norm2 2 x) (norm2 2 y) (dot 2 x y)
          = 2 * dot 2 x y * zonal 2 (k + 1) (norm2 2 x) (norm2 2 y) (dot 2 x y)
            - norm2 2 x * norm2 2 y * zonal 2 k (norm2 2 x) (norm2 2 y) (dot 2 x y) := by
        show (denoteInt (2 * k + 2 : Nat) * dot 2 x y * zonal 2 (k + 1) (norm2 2 x) (norm2 2 y) (dot 2 x y)
          - denoteInt (k + 1 : Nat) * (norm2 2 x * norm2 2 y) * (zonals 2 (norm2 2 x) (norm2 2 y) (dot 2 x y) (k + 1)).1)
            / OfNat.ofNat (k + 2 - 2 + 1) = _
        rw [h3, h4, h6, h7]
        generalize ((k + 1 : Nat) : K) = m at h5 ⊢
        grind
      rw [h8, h1, h2]
      have hr : norm2 2 x = x 0 ^ 2 + x 1 ^ 2 := by show 0 + x 0 ^ 2 + x 1 ^ 2 = _; grind
      have hs : norm2 2 y = y 0 ^ 2 + y 1 ^ 2 := by show 0 + y 0 ^ 2 + y 1 ^ 2 = _; grind
      have ht : dot 2 x y = x 0 * y 0 + x 1 * y 1 := by show 0 + x 0 * y 0 + x 1 * y 1 = _; grind
      rw [hr, hs, ht]
      show _ = (x 0 * (x 0 * (plane x k).1 - x 1 * (plane x k).2) - x 1 * (x 0 * (plane x k).2 + x 1 * (plane x k).1))
          * (y 0 * (y 0 * (plane y k).1 - y 1 * (plane y k).2) - y 1 * (y 0 * (plane y k).2 + y 1 * (plane y k).1))
        + (x 0 * (x 0 * (plane x k).2 + x 1 * (plane x k).1) + x 1 * (x 0 * (plane x k).1 - x 1 * (plane x k).2))
          * (y 0 * (y 0 * (plane y k).2 + y 1 * (plane y k).1) + y 1 * (y 0 * (plane y k).1 - y 1 * (plane y k).2))
      show 2 * (x 0 * y 0 + x 1 * y 1) * ((x 0 * (plane x k).1 - x 1 * (plane x k).2) * (y 0 * (plane y k).1 - y 1 * (plane y k).2)
          + (x 0 * (plane x k).2 + x 1 * (plane x k).1) * (y 0 * (plane y k).2 + y 1 * (plane y k).1))
        - (x 0 ^ 2 + x 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) * ((plane x k).1 * (plane y k).1 + (plane x k).2 * (plane y k).2) = _
      generalize (plane x k).1 = a; generalize (plane x k).2 = b; generalize (plane y k).1 = a'; generalize (plane y k).2 = b'
      grind

theorem positive_two [IsCharP K 0] (k : Nat) : Positive K 2 k := fun n b x => by
  have h1 := square_nonneg (fun i => b i * (plane (x i) k).1) n
  have h2 := square_nonneg (fun i => b i * (plane (x i) k).2) n
  have h3 : (sum n fun i => sum n fun j => b i * b j * zonal 2 k (norm2 2 (x i)) (norm2 2 (x j)) (dot 2 (x i) (x j)))
      = (sum n fun i => sum n fun j => b i * (plane (x i) k).1 * (b j * (plane (x j) k).1))
        + sum n fun i => sum n fun j => b i * (plane (x i) k).2 * (b j * (plane (x j) k).2) := by
    rw [← sum_add]
    refine sum_congr n fun i _ => ?_
    rw [← sum_add]
    refine sum_congr n fun j _ => ?_
    rw [plane_eq]; grind
  rw [h3]; grind

theorem part_nonneg [IsCharP K 0] (c : Nat → K) (a n : Nat) : 0 ≤ (Tree.over (.num a) n).val c := by
  have h1 : run c (Tree.num a).whole = ((1 * (n + 1) : Nat) : K) * (Tree.over (.num a) n).val c := (Tree.over (.num a) n).clear c
  have h2 : 0 ≤ run c (Tree.num a).whole := number_nonneg c a
  have h3 := OrderedRing.pos_natCast_of_pos (R := K) (1 * (n + 1)) (by omega)
  by_cases h4 : 0 ≤ (Tree.over (.num a) n).val c
  · exact h4
  · have := OrderedRing.mul_pos h3 (b := - (Tree.over (.num a) n).val c) (by grind)
    grind

/-- One more dimension. -/
theorem positive_more [IsCharP K 0] {d k : Nat} (h : addition (d + 1) k = true) (g : ∀ l, l ≤ k → Positive K d l) : Positive K (d + 1) k := fun n b x => by
  let half := fun l i => zonal (d + 1 + 2 * l) (k - l) (norm2 d (x i) + x i d ^ 2) (denoteInt 1) (x i d)
  let c := fun i j a => match a with
    | 0 => norm2 d (x i) | 1 => norm2 d (x j) | 2 => dot d (x i) (x j) | 3 => x i d | _ => x j d
  have each : ∀ l, l ≤ k + 1 → 0 ≤ sum n fun i => sum n fun j => b i * b j * (parts (d + 1) k l).val (c i j) := fun l => by
    induction l with
    | zero =>
      intro _
      refine sum_nonneg n fun i _ => sum_nonneg n fun j _ => ?_
      show 0 ≤ b i * b j * denoteInt 0
      rw [zero_eq]; grind
    | succ l ih =>
      intro hl
      have h1 := ih (by omega)
      have h2 := g l (by omega) n (fun i => b i * half l i) x
      let w := share (d + 1) k l l
      have h3 := part_nonneg (fun _ => (0 : K)) w.1 (w.2 - 1)
      have h4 := OrderedRing.mul_nonneg h3 h2
      have h5 : (sum n fun i => sum n fun j => b i * b j * (parts (d + 1) k (l + 1)).val (c i j))
          = (sum n fun i => sum n fun j => b i * b j * (parts (d + 1) k l).val (c i j))
            + (Tree.over (.num w.1) (w.2 - 1)).val (fun _ => (0 : K)) * sum n fun i => sum n fun j =>
              b i * half l i * (b j * half l j) * zonal d l (norm2 d (x i)) (norm2 d (x j)) (dot d (x i) (x j)) := by
        rw [← sum_mul, ← sum_add]
        refine sum_congr n fun i _ => ?_
        rw [← sum_mul, ← sum_add]
        refine sum_congr n fun j _ => ?_
        show b i * b j * ((parts (d + 1) k l).val (c i j) + (Tree.over (.num w.1) (w.2 - 1)).val (c i j)
          * ((zone (d + 1 + 2 * l) (k - l) (.add (.var 0) (.pow (.var 3) 2)) (.num 1) (.var 3)).val (c i j)
            * (zone (d + 1 + 2 * l) (k - l) (.add (.var 1) (.pow (.var 4) 2)) (.num 1) (.var 4)).val (c i j)
            * (zone (d + 1 - 1) l (.var 0) (.var 1) (.var 2)).val (c i j))) = _
        rw [zone_val, zone_val, zone_val]
        show b i * b j * ((parts (d + 1) k l).val (c i j) + (Tree.over (.num w.1) (w.2 - 1)).val (fun _ => 0)
          * (half l i * half l j * zonal d l (norm2 d (x i)) (norm2 d (x j)) (dot d (x i) (x j)))) = _
        grind
      rw [h5]; grind
  have h1 := each (k + 1) (Nat.le_refl _)
  have h2 : ∀ i j, zonal (d + 1) k (norm2 (d + 1) (x i)) (norm2 (d + 1) (x j)) (dot (d + 1) (x i) (x j)) = (parts (d + 1) k (k + 1)).val (c i j) := fun i j => by
    have h3 := vanish (c i j) [] _ _ _ [] h no_rows
    have h4 : (zone (d + 1) k (.add (.var 0) (.pow (.var 3) 2)) (.add (.var 1) (.pow (.var 4) 2)) (.add (.var 2) (.mul (.var 3) (.var 4)))).val (c i j)
      - (parts (d + 1) k (k + 1)).val (c i j) = 0 := h3
    rw [zone_val] at h4
    show zonal (d + 1) k (norm2 d (x i) + x i d ^ 2) (norm2 d (x j) + x j d ^ 2) (dot d (x i) (x j) + x i d * x j d) = _
    have h5 : zonal (d + 1) k (norm2 d (x i) + x i d ^ 2) (norm2 d (x j) + x j d ^ 2) (dot d (x i) (x j) + x i d * x j d)
      - (parts (d + 1) k (k + 1)).val (c i j) = 0 := h4
    grind
  rw [sum_congr n fun i _ => sum_congr n fun j _ => congrArg (b i * b j * ·) (h2 i j)]
  exact h1

def upto (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => upto p n && p n
theorem upto_all {p : Nat → Bool} : (n : Nat) → upto p n = true → ∀ i, i < n → p i = true
  | n + 1, h, i, hi => by
      simp only [upto, Bool.and_eq_true] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with g | g
      · exact upto_all n h.1 i g
      · exact g ▸ h.2
/-- The addition formula in e + 2 dimensions and below, up to degree k. -/
noncomputable def additions (k : Nat) : Nat → Bool
  | 0 => true
  | e + 1 => additions k e && upto (addition (e + 3)) (k + 1)
theorem positive [IsCharP K 0] {k : Nat} : (e : Nat) → additions k e = true → ∀ l, l ≤ k → Positive K (e + 2) l
  | 0, _, l, _ => positive_two l
  | e + 1, h, l, hl => by
      simp only [additions, Bool.and_eq_true] at h
      exact positive_more (upto_all _ h.2 l (by omega)) fun m hm => positive e h.1 m (by omega)
end
end Nietslov.Squares
namespace Nietslov.Squares
open Lean.Grind Lean.Grind.CommRing

/- The unknowns of a pair: 4a stands for number a of all, 4a + 1 and 4a + 2 for
number a of the first and of the second element, and 4a + 3 for number a of
the pair. For one element 2a stands for number a of all and 2a + 1 for its
own number a. Number 0 of an element is its squared length, and number 0 of a
pair is the dot product. -/
def first (v : Nat) : Tree := .var (2 * v - v % 2)
def second (v : Nat) : Tree := .var (2 * v)

/-- A number (a / (m + 1)), a zonal polynomial and a factor for each element. -/
abbrev Table := Nat × Nat × Nat × Tree

/-- What the tables take from each of the pairs: all n + 1 elements are in n
pairs, and each pair counts in both orders. -/
def spread (d n : Nat) : List Table → Tree
  | [] => .num 0
  | (a, m, k, b) :: l =>
    let p := b.at first
    let q := b.at second
    .add (.mul (.over (.num a) m) (.add (.mul (.num (2 * n : Nat)) (.mul (.mul p q) (zone d k (.var 1) (.var 2) (.var 3))))
      (.add (.mul (.pow p 2) (zone d k (.var 1) (.var 1) (.var 1))) (.mul (.pow q 2) (zone d k (.var 2) (.var 2) (.var 2)))))) (spread d n l)

section
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Lean.Grind.Field K]

theorem at_val (f : Nat → Tree) (c : Nat → K) : (t : Tree) → (t.at f).val c = t.val fun v => (f v).val c
  | .num _ | .var _ => rfl
  | .add a b => by show (a.at f).val c + (b.at f).val c = _; rw [at_val f c a, at_val f c b]; rfl
  | .sub a b => by show (a.at f).val c - (b.at f).val c = _; rw [at_val f c a, at_val f c b]; rfl
  | .mul a b => by show (a.at f).val c * (b.at f).val c = _; rw [at_val f c a, at_val f c b]; rfl
  | .over a n => by show (a.at f).val c / OfNat.ofNat (n + 1) = _; rw [at_val f c a]; rfl
  | .pow a k => by show (a.at f).val c ^ k = _; rw [at_val f c a]; rfl

def oneAt (g a : Nat → K) (v : Nat) : K := match v % 2 with
  | 0 => g (v / 2) | _ => a (v / 2)
def pairAt (g a b o : Nat → K) (v : Nat) : K := match v % 4 with
  | 0 => g (v / 4) | 1 => a (v / 4) | 2 => b (v / 4) | _ => o (v / 4)
def own (d : Nat) (x : Nat → K) (u : Nat → K) : Nat → K
  | 0 => norm2 d x | a + 1 => u a
def shared (d : Nat) (x y : Nat → K) (o : Nat → K) : Nat → K
  | 0 => dot d x y | a + 1 => o a

theorem first_val (g a b o : Nat → K) (t : Tree) : (t.at first).val (pairAt g a b o) = t.val (oneAt g a) := by
  rw [at_val]
  refine congrArg (Tree.val · t) (funext fun v => ?_)
  show pairAt g a b o (2 * v - v % 2) = oneAt g a v
  unfold pairAt oneAt
  rcases Nat.mod_two_eq_zero_or_one v with h | h
  · rw [h, show (2 * v - 0) % 4 = 0 by omega, show (2 * v - 0) / 4 = v / 2 by omega]; rfl
  · rw [h, show (2 * v - 1) % 4 = 1 by omega, show (2 * v - 1) / 4 = v / 2 by omega]; rfl
theorem second_val (g a b o : Nat → K) (t : Tree) : (t.at second).val (pairAt g a b o) = t.val (oneAt g b) := by
  rw [at_val]
  refine congrArg (Tree.val · t) (funext fun v => ?_)
  show pairAt g a b o (2 * v) = oneAt g b v
  unfold pairAt oneAt
  rcases Nat.mod_two_eq_zero_or_one v with h | h
  · rw [h, show (2 * v) % 4 = 0 by omega, show (2 * v) / 4 = v / 2 by omega]; rfl
  · rw [h, show (2 * v) % 4 = 2 by omega, show (2 * v) / 4 = v / 2 by omega]; rfl

theorem dot_self (d : Nat) (x : Nat → K) : dot d x x = norm2 d x := sum_congr d fun _ _ => by grind
theorem dot_comm (d : Nat) (x y : Nat → K) : dot d x y = dot d y x := sum_congr d fun _ _ => CommSemiring.mul_comm _ _
theorem distance2_eq (d : Nat) (x y : Nat → K) : distance2 d x y = norm2 d x + norm2 d y - 2 * dot d x y := by
  have h : distance2 d x y = sum d fun c => (x c ^ 2 + y c ^ 2) + (0 - 2) * (x c * y c) := sum_congr d fun _ _ => by grind
  rw [h, sum_add, sum_add, sum_mul]
  show norm2 d x + norm2 d y + (0 - 2) * dot d x y = _
  grind
theorem zonals_comm (d : Nat) (r s t : K) : (k : Nat) → zonals d r s t k = zonals d s r t k
  | 0 | 1 => rfl
  | k + 2 => by rw [zonals, zonals, zonals_comm d r s t (k + 1), CommSemiring.mul_comm r s]

variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem positive_flat (d : Nat) : Positive K d 0 := fun n b x => by
  have h : (sum n fun i => sum n fun j => b i * b j * zonal d 0 (norm2 d (x i)) (norm2 d (x j)) (dot d (x i) (x j)))
      = sum n fun i => sum n fun j => b i * b j := sum_congr n fun i _ => sum_congr n fun j _ => by
    show b i * b j * denoteInt 1 = _
    rw [one_eq]; grind
  rw [h]; exact square_nonneg b n

theorem spread_nonneg [IsCharP K 0] {d n : Nat} (x u : Nat → Nat → K) (g : Nat → K) (o : Nat → Nat → Nat → K) : (l : List Table) →
    All (fun t => Positive K d t.2.2.1) l →
    ∃ t : Nat → Nat → K, 0 ≤ (sum (n + 1) fun i => sum (n + 1) (t i)) ∧
      ∀ i j, (spread d n l).val (pairAt g (own d (x i) (u i)) (own d (x j) (u j)) (shared d (x i) (x j) (o i j))) = (n : K) * (t i j + t j i) + (t i i + t j j)
  | [], _ => ⟨fun _ _ => 0, sum_nonneg _ fun _ _ => sum_nonneg _ fun _ _ => by grind, fun i j => by
      show denoteInt 0 = _
      rw [zero_eq]; grind⟩
  | (a, m, k, b) :: l, h => by
      obtain ⟨t, h1, h2⟩ := spread_nonneg (n := n) x u g o l h.2
      let w := (Tree.over (.num a) m).val fun _ => (0 : K)
      let e := fun i => b.val (oneAt g (own d (x i) (u i)))
      let z := fun i j => zonal d k (norm2 d (x i)) (norm2 d (x j)) (dot d (x i) (x j))
      have h3 : 0 ≤ sum (n + 1) fun i => sum (n + 1) fun j => e i * e j * z i j := h.1 (n + 1) e x
      have h4 := OrderedRing.mul_nonneg (part_nonneg (fun _ => (0 : K)) a m) h3
      refine ⟨fun i j => w * (e i * e j * z i j) + t i j, ?_, fun i j => ?_⟩
      · rw [sum_congr (n + 1) fun i _ => sum_add _ _ _, sum_add, sum_congr (n + 1) fun i _ => sum_mul _ _ _, sum_mul]
        show 0 ≤ w * _ + _
        grind
      · let c := pairAt g (own d (x i) (u i)) (own d (x j) (u j)) (shared d (x i) (x j) (o i j))
        show w * ((Tree.num (2 * n : Nat)).val c * ((b.at first).val c * (b.at second).val c * (zone d k (.var 1) (.var 2) (.var 3)).val c)
          + ((b.at first).val c ^ 2 * (zone d k (.var 1) (.var 1) (.var 1)).val c + (b.at second).val c ^ 2 * (zone d k (.var 2) (.var 2) (.var 2)).val c)) + (spread d n l).val c = _
        rw [h2 i j, first_val, second_val, zone_val, zone_val, zone_val]
        show w * (denoteInt (2 * n : Nat) * (e i * e j * z i j) + (e i ^ 2 * zonal d k (norm2 d (x i)) (norm2 d (x i)) (norm2 d (x i))
          + e j ^ 2 * zonal d k (norm2 d (x j)) (norm2 d (x j)) (norm2 d (x j)))) + _ = _
        have h5 : (denoteInt ((2 * n : Nat) : Int) : K) = 2 * (n : K) := by
          rw [denoteInt_eq, Ring.intCast_natCast, Nat.two_mul, Semiring.natCast_add]; grind
        have h6 : z j i = z i j := by
          show (zonals d (norm2 d (x j)) (norm2 d (x i)) (dot d (x j) (x i)) k).2 = _
          rw [zonals_comm, dot_comm]; rfl
        have h7 : ∀ i, z i i = zonal d k (norm2 d (x i)) (norm2 d (x i)) (norm2 d (x i)) := fun i => by
          show zonal d k _ _ (dot d (x i) (x i)) = _
          rw [dot_self]
        rw [h5, ← h7 i, ← h7 j]
        show _ = (n : K) * (w * (e i * e j * z i j) + t i j + (w * (e j * e i * z j i) + t j i))
          + (w * (e i * e i * z i i) + t i i + (w * (e j * e j * z j j) + t j j))
        rw [h6]; grind

/-- What holds for each pair once the tables took their share holds for the sum. -/
theorem taken [IsCharP K 0] {d n : Nat} {l : List Table} {f : Tree} (h : All (fun t => Positive K d t.2.2.1) l)
    (x u : Nat → Nat → K) (g : Nat → K) (o : Nat → Nat → Nat → K)
    (hp : ∀ i, i < n + 1 → ∀ j, j < i → 0 ≤ (Tree.sub f (spread d n l)).val (pairAt g (own d (x i) (u i)) (own d (x j) (u j)) (shared d (x i) (x j) (o i j)))) :
    0 ≤ pairs (n + 1) fun i j => f.val (pairAt g (own d (x i) (u i)) (own d (x j) (u j)) (shared d (x i) (x j) (o i j))) := by
  obtain ⟨t, h1, h2⟩ := spread_nonneg (n := n) x u g o l h
  refine typical h1 fun i hi j hj => ?_
  rw [← h2 i j]
  exact hp i hi j hj
end
end Nietslov.Squares
/- More points than dimensions. -/
namespace Nietslov.Squares
open Lean.Grind Lean.Grind.CommRing

section
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Lean.Grind.Field K]

/-- More vectors than coordinates have a linear relation. -/
theorem relation : (m : Nat) → (y : Nat → Nat → K) →
    ∃ w : Nat → K, (∃ i, i < m + 1 ∧ w i ≠ 0) ∧ ∀ c, c < m → sum (m + 1) (fun i => w i * y i c) = 0
  | 0, _ => ⟨fun _ => 1, ⟨0, by omega, by grind⟩, fun c hc => absurd hc (Nat.not_lt_zero c)⟩
  | m + 1, y => by
      by_cases h : ∃ c, c < m + 1 ∧ y (m + 1) c ≠ 0
      · obtain ⟨k, hk, hy⟩ := h
        let z := fun i c => y i c - y i k / y (m + 1) k * y (m + 1) c
        obtain ⟨w, ⟨i, hi, hw⟩, g⟩ := relation m fun i c => z i (if c = k then m else c)
        have g : ∀ c, c < m + 1 → sum (m + 1) (fun i => w i * z i c) = 0 := fun c hc => by
          by_cases h1 : c = k
          · rw [sum_congr (m + 1) (g := fun _ => 0) fun i _ => by rw [h1]; show w i * (y i k - y i k / y (m + 1) k * y (m + 1) k) = 0; grind]
            exact sum_zero _
          · by_cases h2 : c = m
            · have := g k (by omega)
              simpa [h2] using this
            · have := g c (by omega)
              simpa [h1] using this
        let e := sum (m + 1) fun i => w i * (y i k / y (m + 1) k)
        refine ⟨fun i => if i = m + 1 then 0 - e else w i, ⟨i, by omega, by simpa [show i ≠ m + 1 by omega] using hw⟩, fun c hc => ?_⟩
        show sum (m + 1) (fun i => (if i = m + 1 then 0 - e else w i) * y i c) + (if m + 1 = m + 1 then 0 - e else w (m + 1)) * y (m + 1) c = 0
        rw [sum_congr (m + 1) (g := fun i => w i * z i c + y (m + 1) c * (w i * (y i k / y (m + 1) k))) fun i hi => by
          rw [ite_eq_right (show ¬ i = m + 1 by omega)]; show _ = w i * (y i c - y i k / y (m + 1) k * y (m + 1) c) + _; grind]
        rw [sum_add, sum_mul, g c hc, ite_eq_left rfl]
        show 0 + y (m + 1) c * e + (0 - e) * y (m + 1) c = 0
        grind
      · refine ⟨fun i => if i = m + 1 then 1 else 0, ⟨m + 1, by omega, by simp; grind⟩, fun c hc => ?_⟩
        have h1 : y (m + 1) c = 0 := Classical.byContradiction fun g => h ⟨c, hc, g⟩
        show sum (m + 1) (fun i => (if i = m + 1 then 1 else 0) * y i c) + (if m + 1 = m + 1 then 1 else 0) * y (m + 1) c = 0
        rw [sum_congr (m + 1) (g := fun _ => 0) fun i hi => by rw [ite_eq_right (show ¬ i = m + 1 by omega)]; grind]
        rw [sum_zero, h1]; grind

theorem products (p q : Nat → K) (a : K) (n : Nat) : (sum n fun i => sum n fun j => p i * q j * a) = a * (sum n p * sum n q) := by
  have h (i : Nat) : (sum n fun j => p i * q j * a) = a * sum n q * p i := by
    rw [sum_congr n (g := fun j => a * p i * q j) fun j _ => by grind, sum_mul]; grind
  rw [sum_congr n fun i _ => h i, sum_mul]; grind

variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem sum_pos {f : Nat → K} : (n : Nat) → (∀ i, i < n → 0 ≤ f i) → (∃ i, i < n ∧ f i ≠ 0) → 0 < sum n f
  | 0, _, ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, ⟨i, hi, g⟩ => by
      have h1 := sum_nonneg n fun i hi => h i (Nat.lt_succ_of_lt hi)
      have h2 := h n (Nat.lt_succ_self n)
      show 0 < sum n f + f n
      by_cases h3 : i = n
      · rw [h3] at g; grind
      · have := sum_pos n (fun i hi => h i (Nat.lt_succ_of_lt hi)) ⟨i, by omega, g⟩
        grind

open Classical in
/-- Radon's theorem: d + 2 points fall into two groups with a common mean. The
squared length of this mean is a mean of dot products between the groups. So
if none is above a, then a is not negative. -/
theorem parted {d : Nat} {a : K} (x : Nat → Nat → K) (h : ∀ i, i < d + 2 → ∀ j, j < i → dot d (x i) (x j) ≤ a) : 0 ≤ a := by
  obtain ⟨w, ⟨k, hk, hw⟩, g⟩ := relation (d + 1) fun i c => if c = d then 1 else x i c
  let p := fun i => if 0 ≤ w i then w i else 0
  let q := fun i => if 0 ≤ w i then 0 else 0 - w i
  have hp : ∀ i, 0 ≤ p i := fun i => by show 0 ≤ if 0 ≤ w i then w i else 0; split <;> grind
  have hq : ∀ i, 0 ≤ q i := fun i => by show 0 ≤ if 0 ≤ w i then 0 else 0 - w i; split <;> grind
  have hpq : ∀ i, p i * q i = 0 := fun i => by show (if 0 ≤ w i then w i else 0) * (if 0 ≤ w i then 0 else 0 - w i) = 0; split <;> grind
  have hd : ∀ i, w i = p i + (0 - 1) * q i := fun i => by show w i = (if 0 ≤ w i then w i else 0) + (0 - 1) * (if 0 ≤ w i then 0 else 0 - w i); split <;> grind
  have mean (y : Nat → K) (hy : sum (d + 2) (fun i => w i * y i) = 0) : sum (d + 2) (fun i => p i * y i) = sum (d + 2) (fun i => q i * y i) := by
    rw [sum_congr _ (g := fun i => p i * y i + (0 - 1) * (q i * y i)) fun i _ => by rw [hd i]; grind, sum_add, sum_mul] at hy
    grind
  have h1 : sum (d + 2) p = sum (d + 2) q := by
    have h2 := mean (fun _ => 1) (by simpa using g d (by omega))
    have h3 (r : Nat → K) : (sum (d + 2) fun i => r i * 1) = sum (d + 2) r := sum_congr _ fun i _ => by grind
    rwa [h3, h3] at h2
  have h2 : 0 < sum (d + 2) p := by
    by_cases h3 : 0 ≤ w k
    · exact sum_pos _ (fun i _ => hp i) ⟨k, hk, by show (if 0 ≤ w k then w k else 0) ≠ 0; rw [ite_eq_left h3]; exact hw⟩
    · rw [h1]; exact sum_pos _ (fun i _ => hq i) ⟨k, hk, by show (if 0 ≤ w k then 0 else 0 - w k) ≠ 0; rw [ite_eq_right h3]; grind⟩
  have h3 : (sum d fun c => (sum (d + 2) fun i => p i * x i c) ^ 2) = sum (d + 2) fun i => sum (d + 2) fun j => p i * q j * dot d (x i) (x j) := by
    rw [sum_congr d (g := fun c => sum (d + 2) fun i => sum (d + 2) fun j => p i * q j * (x i c * x j c)) fun c hc => by
      have h4 := mean (fun i => x i c) (by simpa [show ¬ c = d by omega] using g c (by omega))
      rw [show (sum (d + 2) fun i => p i * x i c) ^ 2 = (sum (d + 2) fun j => q j * x j c) * sum (d + 2) fun i => p i * x i c by rw [← h4]; grind, ← sum_mul]
      refine sum_congr _ fun i _ => ?_
      rw [show (sum (d + 2) fun j => q j * x j c) * (p i * x i c) = p i * x i c * sum (d + 2) fun j => q j * x j c by grind, ← sum_mul]
      exact sum_congr _ fun j _ => by grind]
    rw [sum_swap]
    refine sum_congr _ fun i _ => ?_
    rw [sum_swap]
    exact sum_congr _ fun j _ => sum_mul _ _ _
  have h4 : 0 ≤ sum d fun c => (sum (d + 2) fun i => p i * x i c) ^ 2 := sum_nonneg d fun c _ => OrderedRing.sq_nonneg
  have h5 : 0 ≤ sum (d + 2) fun i => sum (d + 2) fun j => p i * q j * (a - dot d (x i) (x j)) := by
    refine sum_nonneg _ fun i hi => sum_nonneg _ fun j hj => ?_
    rcases Nat.lt_trichotomy i j with e | e | e
    · have := h j hj i e
      rw [dot_comm] at this
      exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (hp i) (hq j)) (by grind)
    · rw [← e, hpq i]; grind
    · have := h i hi j e
      exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (hp i) (hq j)) (by grind)
  have h6 : (sum (d + 2) fun i => sum (d + 2) fun j => p i * q j * (a - dot d (x i) (x j)))
      = a * (sum (d + 2) p * sum (d + 2) q) + (0 - 1) * sum (d + 2) fun i => sum (d + 2) fun j => p i * q j * dot d (x i) (x j) := by
    rw [← products, ← sum_mul, ← sum_add]
    refine sum_congr _ fun i _ => ?_
    rw [← sum_mul, ← sum_add]
    exact sum_congr _ fun j _ => by grind
  rw [h6, ← h3, ← h1] at h5
  by_cases h7 : 0 ≤ a
  · exact h7
  · have := OrderedRing.mul_pos (OrderedRing.mul_pos h2 h2) (b := 0 - a) (by grind)
    grind
end
end Nietslov.Squares
/- One checked identity for all pairs. -/
namespace Nietslov.Squares
open Lean.Grind Lean.Grind.CommRing

/-- The squared length of a x + b y. -/
def mixed (w : Int × Int) : Tree :=
  .add (.add (.mul (.num (w.1 * w.1)) (.var 1)) (.mul (.num (w.2 * w.2)) (.var 2))) (.mul (.num (2 * (w.1 * w.2))) (.var 3))
/-- Such lengths, and the product of two lengths less the square of the dot
product. -/
def always (l : List (Int × Int)) : List Tree := .sub (.mul (.var 1) (.var 2)) (.mul (.var 3) (.var 3)) :: l.map mixed

/-- Whether only numbers of all occur. -/
def Tree.common : Tree → Bool
  | .num _ => true
  | .var i => i % 4 == 0
  | .add a b | .sub a b | .mul a b => a.common && b.common
  | .over a _ | .pow a _ => a.common

/-- What is known about a pair, and how it gives a bound: rows, combinations of
the two points, numbers that no dot product exceeds, tables, and the identity. -/
structure Pair where
  least : List Tree
  zero : List Tree
  mixed : List (Int × Int)
  apart : List (Tree × Nat × List (Nat × List Nat × Terms) × List (Nat × List Nat × Terms))
  tables : List Table
  top : Nat
  size : Nat
  scale : Nat
  squares : List (Nat × List Nat × Terms)
  zeros : List (Nat × List Nat × Terms)

noncomputable def Pair.holds (p : Pair) (d n : Nat) (f : Tree) : Bool :=
  additions p.top (d - 2) && p.tables.all (fun t => t.2.2.1 == 0 || (decide (2 ≤ d) && decide (t.2.2.1 ≤ p.top)))
  && p.apart.all (fun a => a.1.common && decide (d ≤ n)
    && check (p.least ++ always p.mixed) p.zero (.sub a.1 (.var 3)) p.size a.2.1 a.2.2.1 a.2.2.2)
  && check (p.least ++ always p.mixed ++ p.apart.map (·.1)) p.zero (.sub f (spread d (n + 1) p.tables)) p.size p.scale p.squares p.zeros

theorem every {α : Type} : (l : List α) → All (fun _ => True) l
  | [] => trivial
  | _ :: l => ⟨trivial, every l⟩
theorem All.append {α : Type} {p : α → Prop} : {l r : List α} → All p l → All p r → All p (l ++ r)
  | [], _, _, h => h
  | _ :: _, _, g, h => ⟨g.1, All.append g.2 h⟩
theorem All.of {α : Type} {p : α → Prop} {q : α → Bool} (h : ∀ a, q a = true → p a) : (l : List α) → l.all q = true → All p l
  | [], _ => trivial
  | a :: l, g => by
      simp only [List.all_cons, Bool.and_eq_true] at g
      exact ⟨h a g.1, All.of h l g.2⟩
theorem All.and {α : Type} {p : α → Prop} {q : α → Bool} : (l : List α) → All p l → l.all q = true → All (fun a => p a ∧ q a = true) l
  | [], _, _ => trivial
  | a :: l, h, g => by
      simp only [List.all_cons, Bool.and_eq_true] at g
      exact ⟨⟨h.1, g.1⟩, All.and l h.2 g.2⟩

section
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Lean.Grind.Field K]

theorem common_val {g a b o a' b' o' : Nat → K} : (t : Tree) → t.common = true → t.val (pairAt g a b o) = t.val (pairAt g a' b' o')
  | .num _, _ => rfl
  | .var i, h => by
      have h : i % 4 = 0 := by simpa [Tree.common] using h
      show pairAt g a b o i = pairAt g a' b' o' i
      unfold pairAt; rw [h]; rfl
  | .add a b, h => by
      simp only [Tree.common, Bool.and_eq_true] at h
      show a.val _ + b.val _ = a.val _ + b.val _
      rw [common_val a h.1, common_val b h.2]
  | .sub a b, h => by
      simp only [Tree.common, Bool.and_eq_true] at h
      show a.val _ - b.val _ = a.val _ - b.val _
      rw [common_val a h.1, common_val b h.2]
  | .mul a b, h => by
      simp only [Tree.common, Bool.and_eq_true] at h
      show a.val _ * b.val _ = a.val _ * b.val _
      rw [common_val a h.1, common_val b h.2]
  | .over a n, h => by
      show a.val _ / OfNat.ofNat (n + 1) = a.val _ / OfNat.ofNat (n + 1)
      rw [common_val a h]
  | .pow a k, h => by
      show a.val _ ^ k = a.val _ ^ k
      rw [common_val a h]

variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem norm2_nonneg (d : Nat) (x : Nat → K) : 0 ≤ norm2 d x := sum_nonneg d fun _ _ => OrderedRing.sq_nonneg
theorem cauchy (d : Nat) (x y : Nat → K) : 0 ≤ norm2 d x * norm2 d y - dot d x y * dot d x y := by
  have h1 : 0 ≤ sum d fun i => sum d fun j => (x i * y j - x j * y i) ^ 2 := sum_nonneg d fun _ _ => sum_nonneg d fun _ _ => OrderedRing.sq_nonneg
  have h2 : (sum d fun i => sum d fun j => (x i * y j - x j * y i) ^ 2)
      = (sum d fun i => sum d fun j => x i ^ 2 * y j ^ 2 * 1) + ((sum d fun i => sum d fun j => y i ^ 2 * x j ^ 2 * 1)
        + sum d fun i => sum d fun j => x i * y i * (x j * y j) * (0 - 2)) := by
    rw [← sum_add, ← sum_add]
    refine sum_congr d fun i _ => ?_
    rw [← sum_add, ← sum_add]
    exact sum_congr d fun j _ => by grind
  rw [h2, products (fun i => x i ^ 2) (fun j => y j ^ 2), products (fun i => y i ^ 2) (fun j => x j ^ 2), products (fun i => x i * y i) (fun j => x j * y j)] at h1
  have h3 : 0 ≤ 1 * (norm2 d x * norm2 d y) + (1 * (norm2 d y * norm2 d x) + (0 - 2) * (dot d x y * dot d x y)) := h1
  by_cases h4 : 0 ≤ norm2 d x * norm2 d y - dot d x y * dot d x y
  · exact h4
  · grind
theorem number_int (a : Int) : (denoteInt a : K) = (a : K) := denoteInt_eq a
theorem mixed_nonneg (d : Nat) (x y : Nat → K) (g u w o : Nat → K) (l : Int × Int) :
    0 ≤ (mixed l).val (pairAt g (own d x u) (own d y w) (shared d x y o)) := by
  let a : K := denoteInt l.1
  let b : K := denoteInt l.2
  have h1 : (sum d fun c => (a * x c + b * y c) ^ 2) = a * a * norm2 d x + b * b * norm2 d y + 2 * (a * b) * dot d x y := by
    rw [sum_congr d (g := fun c => (a * a * x c ^ 2 + b * b * y c ^ 2) + 2 * (a * b) * (x c * y c)) fun _ _ => by grind, sum_add, sum_add, sum_mul, sum_mul, sum_mul]; rfl
  have h2 : 0 ≤ sum d fun c => (a * x c + b * y c) ^ 2 := sum_nonneg d fun _ _ => OrderedRing.sq_nonneg
  rw [h1] at h2
  show 0 ≤ denoteInt (l.1 * l.1) * norm2 d x + denoteInt (l.2 * l.2) * norm2 d y + denoteInt (2 * (l.1 * l.2)) * dot d x y
  have h3 : (denoteInt (l.1 * l.1) : K) = a * a := by show _ = denoteInt l.1 * denoteInt l.1; rw [number_int, number_int, Ring.intCast_mul]
  have h4 : (denoteInt (l.2 * l.2) : K) = b * b := by show _ = denoteInt l.2 * denoteInt l.2; rw [number_int, number_int, Ring.intCast_mul]
  have h5 : (denoteInt (2 * (l.1 * l.2)) : K) = 2 * (a * b) := by
    show _ = 2 * (denoteInt l.1 * denoteInt l.2)
    rw [number_int, number_int, number_int, Ring.intCast_mul, Ring.intCast_mul, ← number_int 2, two_eq]
  rw [h3, h4, h5]; exact h2
theorem always_hold (d : Nat) (x y : Nat → K) (g u w o : Nat → K) (l : List (Int × Int)) :
    All (fun t => 0 ≤ t.val (pairAt g (own d x u) (own d y w) (shared d x y o))) (always l) :=
  ⟨cauchy d x y, All.map (f := mixed) (p := fun _ => True) (q := fun t => 0 ≤ t.val (pairAt g (own d x u) (own d y w) (shared d x y o)))
    (fun a _ => mixed_nonneg d x y g u w o a) l (every l)⟩

/-- The bound for the sum over all pairs, from rows that hold for each. -/
theorem Pair.alike [IsCharP K 0] {d n : Nat} {f : Tree} (p : Pair) (h : p.holds d n f = true) (x u : Nat → Nat → K) (g : Nat → K) (o : Nat → Nat → Nat → K)
    (hp : ∀ i, i < n + 2 → ∀ j, j < i → All (fun t => 0 ≤ t.val (pairAt g (own d (x i) (u i)) (own d (x j) (u j)) (shared d (x i) (x j) (o i j)))) p.least
      ∧ All (fun t => t.val (pairAt g (own d (x i) (u i)) (own d (x j) (u j)) (shared d (x i) (x j) (o i j))) = 0) p.zero) :
    0 ≤ pairs (n + 2) fun i j => f.val (pairAt g (own d (x i) (u i)) (own d (x j) (u j)) (shared d (x i) (x j) (o i j))) := by
  simp only [Pair.holds, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h5 : All (fun t : Table => Positive K d t.2.2.1) p.tables := All.of (fun t ht => by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
    rcases ht with e | ⟨e, k⟩
    · rw [e]; exact positive_flat d
    · have := positive (K := K) (d - 2) h1 t.2.2.1 k
      rwa [show d - 2 + 2 = d by omega] at this) p.tables h2
  have h6 (i : Nat) (hi : i < n + 2) (j : Nat) (hj : j < i) := All.append (hp i hi j hj).1 (always_hold d (x i) (x j) g (u i) (u j) (o i j) p.mixed)
  have h7 : ∀ a b e, All (fun t : Tree => 0 ≤ t.val (pairAt g a b e)) (p.apart.map (·.1)) := fun a b e =>
    All.map (p := fun r => 0 ≤ r.1.val (pairAt g a b e)) (fun _ h => h) p.apart <| All.of (fun r hr => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      refine parted (d := d) x fun i hi j hj => ?_
      have h8 := bound _ _ _ _ _ _ _ _ hr.2 (h6 i (by omega) j hj) (hp i (by omega) j hj).2
      have h9 : 0 ≤ r.1.val (pairAt g (own d (x i) (u i)) (own d (x j) (u j)) (shared d (x i) (x j) (o i j))) - dot d (x i) (x j) := h8
      rw [common_val (a' := a) (b' := b) (o' := e) r.1 hr.1.1] at h9
      grind) p.apart h3
  exact taken h5 x u g o fun i hi j hj => bound _ _ _ _ _ _ _ _ h4 (All.append (h6 i hi j hj) (h7 _ _ _)) (hp i hi j hj).2
end
end Nietslov.Squares
/- The pairs of a question that names every number. -/
namespace Nietslov.Squares
open Lean.Grind Lean.Grind.CommRing

def pick (l : List (List Nat)) (i a : Nat) : Nat := (l.getD i []).getD a 0
def sumTree : Nat → (Nat → Tree) → Tree
  | 0, _ => .num 0
  | n + 1, f => .add (sumTree n f) (f n)

/-- Where the numbers stand: those of all, the coordinates and further numbers
of each element, and those of each pair j < i in the order 1 0, 2 0, 2 1. -/
structure Places where
  all : List Nat
  points : List (List Nat)
  other : List (List Nat)
  between : List (List Nat)

def Places.length (l : Places) (d i : Nat) : Nat → Tree
  | 0 => sumTree d fun c => .pow (.var (pick l.points i c)) 2
  | a + 1 => .var (pick l.other i a)
def Places.at (l : Places) (d i j v : Nat) : Tree := match v % 4 with
  | 0 => .var (l.all.getD (v / 4) 0)
  | 1 => l.length d i (v / 4)
  | 2 => l.length d j (v / 4)
  | _ => match v / 4 with
    | 0 => sumTree d fun c => .mul (.var (pick l.points i c)) (.var (pick l.points j c))
    | a + 1 => .var (pick l.between (i * (i - 1) / 2 + j) a)

/-- Whether each pair has a row of the question that is a multiple of this one:
its place, and the factor as a fraction. -/
noncomputable def Places.rows (l : Places) (d : Nat) (rows : List Tree) (t : Tree) (size : Nat) (w : List (Nat × Nat × Nat)) (n : Nat) : Bool :=
  upto (fun i => upto (fun j =>
    let k := w.getD (i * (i - 1) / 2 + j) (0, 0, 0)
    check [rows.getD k.1 (.num 0)] [] (t.at (l.at d i j)) size k.2.2 [(k.2.1, [0], [(1, [])])] []) i) n
noncomputable def Places.zeros (l : Places) (d : Nat) (rows : List Tree) (t : Tree) (size : Nat) (w : List (Nat × Int × Nat)) (n : Nat) : Bool :=
  upto (fun i => upto (fun j =>
    let k := w.getD (i * (i - 1) / 2 + j) (0, 0, 0)
    check [] [rows.getD k.1 (.num 0)] (t.at (l.at d i j)) size k.2.2 [] [(0, [], [(k.2.1, [])])]) i) n

/-- Two lists of the same length whose members fit. -/
def fits {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: l, b :: r => f a b && fits f l r
  | _, _ => false
noncomputable def Places.holds (l : Places) (d n : Nat) (p : Pair) (least zero : List Tree) (size : Nat)
    (a : List (List (Nat × Nat × Nat))) (b : List (List (Nat × Int × Nat))) : Bool :=
  fits (fun t w => l.rows d least t size w n) p.least a && fits (fun t w => l.zeros d zero t size w n) p.zero b
/-- The sum over all pairs. -/
def Places.total (l : Places) (d n : Nat) (f : Tree) : Tree := sumTree n fun i => sumTree i fun j => f.at (l.at d i j)

theorem fits_all {α β : Type} {f : α → β → Bool} {p : α → Prop} (h : ∀ a b, f a b = true → p a) : (l : List α) → (r : List β) → fits f l r = true → All p l
  | [], _, _ => trivial
  | _ :: _, [], g => by simp [fits] at g
  | a :: l, b :: r, g => by
      simp only [fits, Bool.and_eq_true] at g
      exact ⟨h a b g.1, fits_all h l r g.2⟩

section
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Lean.Grind.Field K]

theorem sumTree_val (c : Nat → K) (f : Nat → Tree) : (n : Nat) → (sumTree n f).val c = sum n fun i => (f i).val c
  | 0 => zero_eq
  | n + 1 => by show (sumTree n f).val c + (f n).val c = _; rw [sumTree_val c f n]; rfl

noncomputable def Places.x (l : Places) (c : Nat → K) (i a : Nat) : K := c (pick l.points i a)
noncomputable def Places.u (l : Places) (c : Nat → K) (i a : Nat) : K := c (pick l.other i a)
noncomputable def Places.g (l : Places) (c : Nat → K) (a : Nat) : K := c (l.all.getD a 0)
noncomputable def Places.o (l : Places) (c : Nat → K) (i j a : Nat) : K := c (pick l.between (i * (i - 1) / 2 + j) a)
noncomputable def Places.pair (l : Places) (d : Nat) (c : Nat → K) (i j : Nat) : Nat → K :=
  pairAt (l.g c) (own d (l.x c i) (l.u c i)) (own d (l.x c j) (l.u c j)) (shared d (l.x c i) (l.x c j) (l.o c i j))

theorem Places.at_val (l : Places) (d : Nat) (c : Nat → K) (i j : Nat) (t : Tree) : (t.at (l.at d i j)).val c = t.val (l.pair d c i j) := by
  rw [Squares.at_val]
  refine congrArg (Tree.val · t) (funext fun v => ?_)
  have h (i a : Nat) : (l.length d i a).val c = own d (l.x c i) (l.u c i) a := by
    cases a with
    | zero => exact sumTree_val c _ d
    | succ a => rfl
  unfold Places.at Places.pair pairAt
  split
  · rfl
  · exact h i _
  · exact h j _
  · split
    · next e => rw [e]; exact sumTree_val c _ d
    · next e => rw [e]; rfl

variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] [IsCharP K 0]

theorem Places.rows_hold {l : Places} {d n B : Nat} {rows : List Tree} {t : Tree} {w : List (Nat × Nat × Nat)} (h : l.rows d rows t B w n = true)
    {c : Nat → K} (g : All (fun t => 0 ≤ t.val c) rows) (i : Nat) (hi : i < n) (j : Nat) (hj : j < i) : 0 ≤ t.val (l.pair d c i j) := by
  have h1 := bound c _ _ _ _ _ _ _ (upto_all i (upto_all n h i hi) j hj)
    (row (All.get (p := fun t => 0 ≤ t.val c) (number_nonneg c 0) rows g _) no_rows) no_rows
  rwa [l.at_val] at h1
theorem Places.zeros_hold {l : Places} {d n B : Nat} {rows : List Tree} {t : Tree} {w : List (Nat × Int × Nat)} (h : l.zeros d rows t B w n = true)
    {c : Nat → K} (g : All (fun t => t.val c = 0) rows) (i : Nat) (hi : i < n) (j : Nat) (hj : j < i) : t.val (l.pair d c i j) = 0 := by
  have h1 := vanish c _ _ _ _ _ (upto_all i (upto_all n h i hi) j hj)
    (row (All.get (p := fun t => t.val c = 0) (run_zero c) rows g _) no_rows)
  rwa [l.at_val] at h1
theorem Places.hold {l : Places} {d n B : Nat} {p : Pair} {least zero : List Tree} {a b} (h : l.holds d n p least zero B a b = true)
    {c : Nat → K} (h1 : All (fun t => 0 ≤ t.val c) least) (h2 : All (fun t => t.val c = 0) zero) (i : Nat) (hi : i < n) (j : Nat) (hj : j < i) :
    All (fun t => 0 ≤ t.val (l.pair d c i j)) p.least ∧ All (fun t => t.val (l.pair d c i j) = 0) p.zero := by
  simp only [Places.holds, Bool.and_eq_true] at h
  exact ⟨fits_all (p := fun t => 0 ≤ t.val (l.pair d c i j)) (fun t w g => l.rows_hold g h1 i hi j hj) _ _ h.1,
    fits_all (p := fun t => t.val (l.pair d c i j) = 0) (fun t w g => l.zeros_hold g h2 i hi j hj) _ _ h.2⟩

/-- The sum over all pairs of a question that names every number. -/
theorem Places.sum_nonneg {l : Places} {d n B : Nat} {f : Tree} {p : Pair} (h : p.holds d n f = true) {least zero : List Tree} {a b}
    (g : l.holds d (n + 2) p least zero B a b = true) {c : Nat → K} (h1 : All (fun t => 0 ≤ t.val c) least) (h2 : All (fun t => t.val c = 0) zero) :
    0 ≤ (l.total d (n + 2) f).val c := by
  have h3 := p.alike h (l.x c) (l.u c) (l.g c) (l.o c) (l.hold g h1 h2)
  have h4 : (l.total d (n + 2) f).val c = pairs (n + 2) fun i j => f.val (l.pair d c i j) := by
    rw [Places.total, sumTree_val]
    refine sum_congr _ fun i _ => ?_
    rw [sumTree_val]
    exact sum_congr _ fun j _ => l.at_val d c i j f
  rw [h4]; exact h3
end
end Nietslov.Squares
/- Points that count only if their mark is one. -/
namespace Nietslov.Squares
open Lean.Grind Lean.Grind.CommRing

/-- The equation of a mark that is zero or one. -/
def mark (t : Tree) : Tree := .sub (.mul t t) t
/-- Whether each element has the equation of its mark as a multiple of a row. -/
noncomputable def Places.marks (l : Places) (rows : List Tree) (size : Nat) (w : List (Nat × Int × Nat)) (n : Nat) : Bool :=
  upto (fun i =>
    let k := w.getD i (0, 0, 0)
    check [] [rows.getD k.1 (.num 0)] (mark (.var (pick l.other i 0))) size k.2.2 [] [(0, [], [(k.2.1, [])])]) n
/-- How many marks more could be one. -/
def Places.rest (l : Places) (n k : Nat) : Tree := .sub (.num k) (sumTree n fun i => .var (pick l.other i 0))
/-- What each mark adds if it is one, and if it is zero. -/
def Places.gains (l : Places) (n : Nat) (w : List (Nat × Nat)) : Tree := sumTree n fun i =>
  let z := .var (pick l.other i 0)
  .add (.mul (.num (w.getD i (0, 0)).1) z) (.mul (.num (w.getD i (0, 0)).2) (.sub (.num 1) z))
/-- The same facts about a pair whose marks are one. -/
def Pair.marked (p : Pair) : Pair := { p with zero := p.zero ++ [.sub (.var 5) (.num 1), .sub (.var 6) (.num 1)] }

section
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Lean.Grind.Field K]

theorem marked_one {z : K} (h : z * z - z = 0) : z = 0 ∨ z = 1 := by
  have h1 : z * (z - 1) = 0 := by grind
  rcases Field.of_mul_eq_zero h1 with e | e
  · exact .inl e
  · exact .inr (by grind)

variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

/-- Marks add up to a whole number. -/
theorem sum_whole (z : Nat → K) : (n : Nat) → (∀ i, i < n → z i = 0 ∨ z i = 1) → ∃ k : Nat, sum n z = (k : K)
  | 0, _ => ⟨0, Semiring.natCast_zero.symm⟩
  | n + 1, h => by
      have ⟨k, hk⟩ := sum_whole z n fun i hi => h i (by omega)
      rcases h n (by omega) with e | e
      · exact ⟨k, by show sum n z + z n = _; rw [hk, e, Semiring.add_zero]⟩
      · exact ⟨k + 1, by show sum n z + z n = _; rw [hk, e, Semiring.natCast_succ]⟩

/-- Either more than k marks are one, or they add up to at most k. -/
theorem counted (z : Nat → K) : (n k : Nat) → (∀ i, i < n → z i = 0 ∨ z i = 1) →
    (∃ s : Nat → Nat, (∀ i, i < k + 1 → s i < n ∧ z (s i) = 1) ∧ ∀ i, i < k + 1 → ∀ j, j < i → s j < s i) ∨ sum n z ≤ (k : K)
  | 0, k, _ => .inr (OrderedRing.natCast_nonneg)
  | n + 1, k, h => by
      have hn := fun i (hi : i < n) => h i (by omega)
      rcases h n (by omega) with e | e
      · rcases counted z n k hn with ⟨s, h1, h2⟩ | h1
        · exact .inl ⟨s, fun i hi => ⟨by have := (h1 i hi).1; omega, (h1 i hi).2⟩, h2⟩
        · exact .inr (by show sum n z + z n ≤ _; rw [e, Semiring.add_zero]; exact h1)
      · cases k with
        | zero => exact .inl ⟨fun _ => n, fun _ _ => ⟨Nat.lt_succ_self n, e⟩, fun i hi j hj => by omega⟩
        | succ k =>
          rcases counted z n k hn with ⟨s, h1, h2⟩ | h1
          · refine .inl ⟨fun i => if i < k + 1 then s i else n, fun i hi => ?_, fun i hi j hj => ?_⟩
            · by_cases g : i < k + 1
              · simp only [g, ite_true]; exact ⟨by have := (h1 i g).1; omega, (h1 i g).2⟩
              · simp only [g, ite_false]; exact ⟨by omega, e⟩
            · have hj' : j < k + 1 := by omega
              by_cases g : i < k + 1
              · simp only [g, hj', ite_true]; exact h2 i g j hj
              · simp only [g, hj', ite_true, ite_false]; exact (h1 j hj').1
          · exact .inr (by show sum n z + z n ≤ _; rw [e, Semiring.natCast_succ]; grind)

theorem pairs_low {g : Nat → Nat → K} (n : Nat) (h : ∀ i j, g i j = 0 - 1) : pairs (n + 2) g < 0 := by
  have h1 : pairs (n + 2) g = (0 - 1) * pairs (n + 2) fun _ _ => (1 : K) := by
    rw [← pairs_mul]
    exact congrArg (pairs (n + 2)) (funext fun i => funext fun j => by rw [h]; grind)
  have one : (0 : K) < 1 := OrderedRing.zero_lt_one
  have h2 : 0 ≤ pairs (n + 1) fun _ _ => (1 : K) := pairs_nonneg _ fun _ _ _ _ => Std.le_of_lt one
  have h3 : 0 ≤ sum n fun _ => (1 : K) := sum_nonneg n fun _ _ => Std.le_of_lt one
  have h4 : pairs (n + 2) (fun _ _ => (1 : K)) = pairs (n + 1) (fun _ _ => (1 : K)) + ((sum n fun _ => (1 : K)) + 1) := rfl
  rw [h1, h4]; grind

variable [IsCharP K 0]

theorem Places.marks_hold {l : Places} {n B : Nat} {rows : List Tree} {w : List (Nat × Int × Nat)} (h : l.marks rows B w n = true)
    {c : Nat → K} (g : All (fun t => t.val c = 0) rows) (i : Nat) (hi : i < n) : c (pick l.other i 0) = 0 ∨ c (pick l.other i 0) = 1 :=
  marked_one (vanish c _ _ _ _ _ (upto_all n h i hi) (row (All.get (p := fun t => t.val c = 0) (run_zero c) rows g _) no_rows))

theorem Places.gains_nonneg {l : Places} {n B : Nat} {zero : List Tree} {w} (m : l.marks zero B w n = true) {c : Nat → K}
    (h : All (fun t => t.val c = 0) zero) (v : List (Nat × Nat)) : 0 ≤ (l.gains n v).val c := by
  rw [Places.gains, sumTree_val]
  refine Squares.sum_nonneg n fun i hi => ?_
  show 0 ≤ run c (.num (v.getD i (0, 0)).1) * c (pick l.other i 0) + run c (.num (v.getD i (0, 0)).2) * (denoteInt 1 - c (pick l.other i 0))
  have h1 := number_nonneg c (v.getD i (0, 0)).1
  have h2 := number_nonneg c (v.getD i (0, 0)).2
  rw [one_eq]
  rcases l.marks_hold m h i hi with e | e <;> rw [e] <;> grind

theorem Places.rest_val (l : Places) (c : Nat → K) (n k : Nat) : (l.rest n k).val c = (k : K) - sum n fun i => c (pick l.other i 0) := by
  show denoteInt (k : Int) - (sumTree n _).val c = _
  rw [sumTree_val, denoteInt_eq, Ring.intCast_natCast]; rfl

/-- If the pair proof breaks for k + 2 points with mark one, no more than k + 1 marks are one. -/
theorem Places.count {l : Places} {d n k B : Nat} {p : Pair} (h : p.marked.holds d k (.num (-1)) = true) {least zero : List Tree} {a b w}
    (g : l.holds d n p least zero B a b = true) (m : l.marks zero B w n = true) {c : Nat → K} (h1 : All (fun t => 0 ≤ t.val c) least)
    (h2 : All (fun t => t.val c = 0) zero) : 0 ≤ (l.rest n (k + 1)).val c := by
  rw [l.rest_val]
  rcases counted (fun i => c (pick l.other i 0)) n (k + 1) (l.marks_hold m h2) with ⟨s, h3, h4⟩ | h3
  · have h5 := p.marked.alike h (fun i => l.x c (s i)) (fun i => l.u c (s i)) (l.g c) (fun i j => l.o c (s i) (s j)) fun i hi j hj => by
      have h6 := l.hold g h1 h2 (s i) (h3 i hi).1 (s j) (h4 i hi j hj)
      refine ⟨h6.1, All.append h6.2 ⟨?_, ?_, trivial⟩⟩
      · show c (pick l.other (s i) 0) - denoteInt 1 = 0
        rw [(h3 i hi).2, one_eq]; grind
      · show c (pick l.other (s j) 0) - denoteInt 1 = 0
        rw [(h3 j (by omega)).2, one_eq]; grind
    have h6 := pairs_low (K := K) (g := fun _ _ => denoteInt (-1)) k fun _ _ => by
      have : (denoteInt (-1) : K) = - denoteInt 1 := rfl
      rw [this, one_eq]; grind
    have h7 : 0 ≤ pairs (k + 2) fun _ _ => (denoteInt (-1) : K) := h5
    exact absurd (Std.lt_of_le_of_lt h7 h6) Std.lt_irrefl
  · exact gap h3

/-- Marks whose sum is below k + 1 add up to at most k. -/
theorem Places.limit {l : Places} {n k B : Nat} {zero : List Tree} {w} (m : l.marks zero B w n = true) {c : Nat → K}
    (h : All (fun t => t.val c = 0) zero) (g : (sumTree n fun i => .var (pick l.other i 0)).val c < (Tree.num (k + 1 : Nat)).val c) :
    0 ≤ (l.rest n k).val c := by
  rw [l.rest_val]
  have ⟨j, hj⟩ := sum_whole (fun i => c (pick l.other i 0)) n (l.marks_hold m h)
  rw [sumTree_val] at g
  have h1 : (sum n fun i => (Tree.var (pick l.other i 0)).val c) = (j : K) := hj
  have h2 : (Tree.num (k + 1 : Nat)).val c = ((k + 1 : Nat) : K) := by
    show denoteInt ((k + 1 : Nat) : Int) = _
    rw [denoteInt_eq, Ring.intCast_natCast]
  rw [h1, h2] at g
  have h3 := OrderedRing.natCast_le_natCast_of_le (R := K) j k (Nat.le_of_lt_succ (OrderedRing.lt_of_natCast_lt_natCast _ _ g))
  rw [hj]; exact gap h3
end
end Nietslov.Squares
