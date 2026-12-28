/- Tables of low rank. The product of two thin tables follows at most r
directions, so its squared distance to a given table is at least what the given
one has outside the r widest. Each direction u is taken off in turn: what is
left of all vectors is at a right angle to u. -/
namespace Nietslov.Rank
open Lean.Grind Nietslov.Squares

section
variable {K : Type} [Lean.Grind.Field K]

def sum (f : Nat → K) : Nat → K
  | 0 => 0
  | n + 1 => sum f n + f n
theorem sum_sub (b : K) (f g : Nat → K) : (n : Nat) → sum (fun i => f i - b * g i) n = sum f n - b * sum g n
  | 0 => by show (0 : K) = 0 - b * 0; grind
  | n + 1 => by show sum _ n + _ = sum f n + f n - b * (sum g n + g n); rw [sum_sub b f g n]; grind
abbrev dot (m : Nat) (x y : Nat → K) : K := sum (fun i => x i * y i) m
theorem dot_swap (m : Nat) (x y : Nat → K) : dot m x y = dot m y x := by
  show sum _ m = sum _ m
  congr 1; funext i; grind
theorem dot_lin (m : Nat) (b : K) (x y z : Nat → K) : dot m (fun i => x i - b * y i) z = dot m x z - b * dot m y z := by
  rw [← sum_sub b]
  show sum _ m = sum _ m
  congr 1; funext i; grind

/-- What a vector has besides its part along u, if s times the square of u is
one. -/
def off (m : Nat) (u : Nat → K) (s : K) (x : Nat → K) : Nat → K := fun i => x i - s * dot m u x * u i
theorem off_dot (m : Nat) (u : Nat → K) (s : K) (x y : Nat → K) : dot m (off m u s x) y = dot m x y - s * dot m u x * dot m u y := dot_lin ..
theorem off_swap (m : Nat) (u : Nat → K) (s : K) (x y : Nat → K) : dot m x (off m u s y) = dot m (off m u s x) y := by
  rw [dot_swap, off_dot, off_dot, dot_swap m y x]; grind
theorem off_self (m : Nat) (u : Nat → K) {s : K} (h : s * dot m u u = 1) (x : Nat → K) :
    dot m (off m u s x) (off m u s x) = dot m x x - s * (dot m u x * dot m u x) := by
  rw [off_dot, off_swap, off_swap, off_dot, off_dot]; grind
/-- What is left of a vector without v k times the vector k. -/
def miss (a v : Nat → K) (U : Nat → Nat → K) : Nat → Nat → K
  | 0, i => a i
  | r + 1, i => miss a v U r i - v r * U r i
theorem off_miss (m : Nat) (u : Nat → K) (s : K) (a v : Nat → K) (U : Nat → Nat → K) : (r : Nat) →
    off m u s (miss a v U r) = miss (off m u s a) v (fun k => off m u s (U k)) r
  | 0 => rfl
  | r + 1 => by
      funext i
      show miss a v U r i - v r * U r i - s * dot m u (fun i => miss a v U r i - v r * U r i) * u i = miss _ v _ r i - v r * off m u s (U r) i
      rw [← off_miss m u s a v U r, dot_swap, dot_lin, dot_swap m _ u, dot_swap m _ u]
      show _ = miss a v U r i - s * dot m u (miss a v U r) * u i - v r * (U r i - s * dot m u (U r) * u i)
      grind
end

section
variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem square_nonneg (a : K) : 0 ≤ a * a := by have := OrderedRing.sq_nonneg (a := a); grind
theorem sum_nonneg {f : Nat → K} (h : ∀ i, 0 ≤ f i) : (n : Nat) → 0 ≤ sum f n
  | 0 => Std.IsPreorder.le_refl _
  | n + 1 => by have := sum_nonneg h n; have := h n; show 0 ≤ sum f n + f n; grind
theorem sum_le {f g : Nat → K} (h : ∀ i, f i ≤ g i) : (n : Nat) → sum f n ≤ sum g n
  | 0 => Std.IsPreorder.le_refl _
  | n + 1 => by have := sum_le h n; have := h n; show sum f n + f n ≤ sum g n + g n; grind
theorem dot_none (u : Nat → K) : (m : Nat) → dot m u u = 0 → (x : Nat → K) → dot m u x = 0
  | 0, _, _ => rfl
  | m + 1, h, x => by
      have h : dot m u u + u m * u m = 0 := h
      have h1 : 0 ≤ dot m u u := sum_nonneg (fun i => square_nonneg (u i)) m
      have h2 := square_nonneg (u m)
      have h3 : u m = 0 := by have : u m * u m = 0 := by grind
                              grind
      show dot m u x + u m * x m = 0
      rw [dot_none u m (by grind) x, h3]; grind

/-- With t and the directions Y as weights every vector w is at least as long
as its products with the columns A. -/
theorem nearest (m n q : Nat) {t : K} (ht : 0 ≤ t) {d : Nat → K} (hd : ∀ l, 0 ≤ d l) (V : Nat → Nat → K) :
    (r : Nat) → (A Y U : Nat → Nat → K) →
    (∀ w, sum (fun j => dot m w (A j) * dot m w (A j)) n ≤ t * dot m w w + sum (fun l => d l * (dot m w (Y l) * dot m w (Y l))) q) →
    sum (fun j => dot m (A j) (A j)) n
      ≤ sum (fun j => dot m (miss (A j) (V j) U r) (miss (A j) (V j) U r)) n + sum (fun _ => t) r + sum (fun l => d l * dot m (Y l) (Y l)) q
  | 0, A, Y, U, _ => by
      have := sum_nonneg (fun l => OrderedRing.mul_nonneg (hd l) (sum_nonneg (fun i => square_nonneg (Y l i)) m)) q
      show sum _ n ≤ sum (fun j => dot m (A j) (A j)) n + 0 + _
      grind
  | r + 1, A, Y, U, H => by
      show _ ≤ _ + (sum (fun _ => t) r + t) + _
      by_cases h : dot m (U r) (U r) = 0
      · have g := nearest m n q ht hd V r A Y U H
        have e : (fun j => dot m (miss (A j) (V j) U (r + 1)) (miss (A j) (V j) U (r + 1))) = fun j => dot m (miss (A j) (V j) U r) (miss (A j) (V j) U r) := by
          funext j
          show dot m (fun i => miss (A j) (V j) U r i - V j r * U r i) _ = _
          rw [dot_lin, dot_none _ m h, dot_swap]
          show dot m (fun i => miss (A j) (V j) U r i - V j r * U r i) _ - _ = _
          rw [dot_lin, dot_none _ m h]; grind
        rw [e]; grind
      · have h1 : 0 < dot m (U r) (U r) := by
          have := sum_nonneg (fun i => square_nonneg (U r i)) m
          grind
        generalize hs : (dot m (U r) (U r))⁻¹ = s
        have h2 : s * dot m (U r) (U r) = 1 := by grind
        have h3 : 0 ≤ s := by
          have := Field.IsOrdered.inv_nonneg_iff (a := dot m (U r) (U r))
          grind
        have g := nearest m n q ht hd V r (fun j => off m (U r) s (A j)) (fun l => off m (U r) s (Y l)) (fun k => off m (U r) s (U k)) fun w => by
          have a := H (off m (U r) s w)
          have b := OrderedRing.mul_nonneg ht (OrderedRing.mul_nonneg h3 (square_nonneg (dot m (U r) w)))
          simp only [off_swap m (U r) s w]
          rw [off_self m (U r) h2 w] at a
          grind
        have a := OrderedRing.mul_nonneg h3 (gap (H (U r)))
        rw [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.left_distrib, ← Semiring.mul_assoc, CommRing.mul_comm s t, Semiring.mul_assoc, h2] at a
        have b := sum_le (fun j => show dot m (miss (off m (U r) s (A j)) (V j) (fun k => off m (U r) s (U k)) r) (miss (off m (U r) s (A j)) (V j) (fun k => off m (U r) s (U k)) r)
            ≤ dot m (miss (A j) (V j) U (r + 1)) (miss (A j) (V j) U (r + 1)) by
          have e : miss (off m (U r) s (A j)) (V j) (fun k => off m (U r) s (U k)) r = off m (U r) s (miss (A j) (V j) U (r + 1)) := by
            rw [off_miss]; funext i
            show _ = miss _ _ _ r i - V j r * (U r i - s * dot m (U r) (U r) * U r i)
            grind
          have := OrderedRing.mul_nonneg h3 (square_nonneg (dot m (U r) (miss (A j) (V j) U (r + 1))))
          rw [e, off_self m (U r) h2]; grind) n
        simp only [off_self m (U r) h2] at g
        have e : (fun l => d l * (dot m (Y l) (Y l) - s * (dot m (U r) (Y l) * dot m (U r) (Y l)))) = fun l => d l * dot m (Y l) (Y l) - s * (d l * (dot m (U r) (Y l) * dot m (U r) (Y l))) := by
          funext; grind
        rw [sum_sub, e, sum_sub] at g
        clear H h h1 h2 e
        grind
end

/-- A sum as an expression. -/
def sumTree (f : Nat → Tree) : Nat → Tree
  | 0 => .num 0
  | n + 1 => .add (sumTree f n) (f n)
def dotTree (m : Nat) (x y : Nat → Tree) : Tree := sumTree (fun i => .mul (x i) (y i)) m
def missTree (a v : Nat → Tree) (U : Nat → Nat → Tree) : Nat → Nat → Tree
  | 0, i => a i
  | r + 1, i => .sub (missTree a v U r i) (.mul (v r) (U r i))
/-- A fraction, by its first number and one less than its second. -/
def number (q : Int × Nat) : Tree := .over (.num q.1) q.2
def entry (l : List (List (Int × Nat))) (i j : Nat) : Tree := number ((l.getD i []).getD j (0, 0))
def unknown (l : List (List Nat)) (i j : Nat) : Tree := .var ((l.getD i []).getD j 0)

/-- The entry of a table of expressions. -/
def cell (l : List (List Tree)) (i j : Nat) : Tree := (l.getD i []).getD j (.num 0)
/-- Whether an expression has no unknown before this one. -/
def free (m : Nat) : Tree → Bool
  | .num _ => true
  | .var i => Nat.ble m i
  | .add a b | .sub a b | .mul a b => free m a && free m b
  | .over a _ | .pow a _ => free m a

/-- A table by its columns, and the unknowns of two thin tables: for every
direction those of the rows, for every column its own. The weights are one
number for all directions, and further directions with their shares. They may
have roots, whose numbers are not below `size`. -/
structure Fit where
  size : Nat
  table : List (List (Int × Nat))
  rows : List (List Nat)
  columns : List (List Nat)
  cut : Tree
  shares : List Tree
  wide : List (List Tree)
namespace Fit
variable (F : Fit)
def fits : Bool := free F.size F.cut && (F.shares.all (free F.size) && F.wide.all fun y => y.all (free F.size))
/-- What the weights leave of the squared length of a vector, besides its
products with the columns. -/
def widths : Tree :=
  .sub (.add (.mul F.cut (dotTree F.size .var .var))
      (sumTree (fun l => .mul (F.shares.getD l (.num 0)) (.mul (dotTree F.size .var (cell F.wide l)) (dotTree F.size .var (cell F.wide l)))) F.wide.length))
    (sumTree (fun j => .mul (dotTree F.size .var (entry F.table j)) (dotTree F.size .var (entry F.table j))) F.table.length)
def missed (j : Nat) : Nat → Tree := missTree (entry F.table j) (unknown F.columns j) (unknown F.rows) F.rows.length
/-- The squared distance less what it has to be. -/
def gap : Tree :=
  .sub (.add (.add (sumTree (fun j => dotTree F.size (F.missed j) (F.missed j)) F.table.length) (sumTree (fun _ => F.cut) F.rows.length))
      (sumTree (fun l => .mul (F.shares.getD l (.num 0)) (dotTree F.size (cell F.wide l) (cell F.wide l))) F.wide.length))
    (sumTree (fun j => dotTree F.size (entry F.table j) (entry F.table j)) F.table.length)
end Fit

section
open Lean.Grind.CommRing
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Lean.Grind.Field K] (c : Nat → K)
theorem sum_val (f : Nat → Tree) : (n : Nat) → (sumTree f n).val c = sum (fun i => (f i).val c) n
  | 0 => (denoteInt_eq 0).trans Ring.intCast_zero
  | n + 1 => congrArg (· + (f n).val c) (sum_val f n)
theorem dot_val (m : Nat) (x y : Nat → Tree) : (dotTree m x y).val c = dot m (fun i => (x i).val c) (fun i => (y i).val c) := sum_val ..
theorem miss_val (a v : Nat → Tree) (U : Nat → Nat → Tree) (i : Nat) : (r : Nat) →
    (missTree a v U r i).val c = miss (fun i => (a i).val c) (fun k => (v k).val c) (fun k i => (U k i).val c) r i
  | 0 => rfl
  | r + 1 => congrArg (· - (v r).val c * (U r i).val c) (miss_val a v U i r)

/-- A vector for the first unknowns, before the others. -/
def before (m : Nat) (w c : Nat → K) (i : Nat) : K := cond (Nat.ble m i) (c i) (w i)
theorem free_val (m : Nat) (w : Nat → K) : (t : Tree) → free m t = true → t.val (before m w c) = t.val c
  | .num _, _ => rfl
  | .var i, h => by show cond _ _ _ = c i; rw [show Nat.ble m i = true from h]; rfl
  | .add a b, h => by have ⟨h, g⟩ := Bool.and_eq_true_iff.1 h; show _ + _ = _ + _; rw [free_val m w a h, free_val m w b g]
  | .sub a b, h => by have ⟨h, g⟩ := Bool.and_eq_true_iff.1 h; show _ - _ = _ - _; rw [free_val m w a h, free_val m w b g]
  | .mul a b, h => by have ⟨h, g⟩ := Bool.and_eq_true_iff.1 h; show _ * _ = _ * _; rw [free_val m w a h, free_val m w b g]
  | .over a n, h => by show _ / _ = _ / _; rw [free_val m w a h]
  | .pow a k, h => by show _ ^ k = _ ^ k; rw [free_val m w a h]
theorem free_get {m : Nat} : {l : List Tree} → l.all (free m) = true → (i : Nat) → free m (l.getD i (.num 0)) = true
  | [], _, _ => rfl
  | _ :: _, h, 0 => (Bool.and_eq_true_iff.1 h).1
  | _ :: l, h, i + 1 => free_get (l := l) (Bool.and_eq_true_iff.1 h).2 i
theorem free_cell {m : Nat} : {l : List (List Tree)} → (l.all fun y => y.all (free m)) = true → (i j : Nat) → free m (cell l i j) = true
  | [], _, _, _ => rfl
  | _ :: _, h, 0, j => free_get (Bool.and_eq_true_iff.1 h).1 j
  | _ :: l, h, i + 1, j => free_cell (l := l) (Bool.and_eq_true_iff.1 h).2 i j
theorem dot_before (m : Nat) (w x : Nat → K) : (n : Nat) → n ≤ m → dot n (before m w c) x = dot n w x
  | 0, _ => rfl
  | n + 1, h => by
      show dot n _ x + before m w c n * x n = dot n w x + w n * x n
      have : Nat.ble m n = false := by cases e : Nat.ble m n; rfl; have := Nat.le_of_ble_eq_true e; omega
      rw [dot_before m w x n (by omega), show before m w c n = w n by show cond _ _ _ = _; rw [this]; rfl]

variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]
theorem all_get : {l : List Tree} → All (fun t => 0 ≤ t.val c) l → (i : Nat) → 0 ≤ (l.getD i (.num 0)).val c
  | [], _, _ => by show 0 ≤ (Tree.num 0).val c; rw [show (Tree.num 0).val c = 0 from (denoteInt_eq 0).trans Ring.intCast_zero]; exact Std.IsPreorder.le_refl _
  | _ :: _, h, 0 => h.1
  | _ :: _, h, i + 1 => all_get h.2 i
theorem fall {a b : K} (h : 0 ≤ b - a) : a ≤ b := by grind
/-- No product of two thin tables is nearer. -/
theorem Fit.nearest (F : Fit) (hF : F.fits = true) (hc : 0 ≤ F.cut.val c) (hd : All (fun t => 0 ≤ t.val c) F.shares)
    (hw : ∀ w : Nat → K, 0 ≤ F.widths.val (before F.size w c)) : 0 ≤ F.gap.val c := by
  have ⟨f1, f2⟩ := Bool.and_eq_true_iff.1 hF
  have ⟨f2, f3⟩ := Bool.and_eq_true_iff.1 f2
  have g := Rank.nearest F.size F.table.length F.wide.length hc (all_get c hd)
    (fun j k => (unknown F.columns j k).val c) F.rows.length (fun j i => (entry F.table j i).val c) (fun l i => (cell F.wide l i).val c) (fun k i => (unknown F.rows k i).val c) fun w => by
      have e := hw w
      have v : (fun i => (Tree.var i).val (before F.size w c)) = before F.size w c := rfl
      have e1 := fun l => free_val c F.size w _ (free_get f2 l)
      have e2 := fun l i => free_val c F.size w _ (free_cell f3 l i)
      have e3 : ∀ j i, (entry F.table j i).val (before F.size w c) = (entry F.table j i).val c := fun _ _ => rfl
      have e4 := fun x => dot_before c F.size w x F.size (Nat.le_refl _)
      have e5 : dot F.size (before F.size w c) (before F.size w c) = dot F.size w w := by rw [e4, dot_swap, e4]
      simp only [Fit.widths, Tree.val, dot_val, sum_val, free_val c F.size w _ f1, e1, e2, e3] at e
      simp only [e5, e4] at e
      exact fall e
  simp only [Fit.gap, Fit.missed, Tree.val, dot_val, sum_val, miss_val]
  exact Nietslov.Squares.gap g
end
end Nietslov.Rank
