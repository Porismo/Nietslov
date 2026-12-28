/- Determinants. The square of one is at most the product of the squares of its
rows, and that is at most a power of their mean. -/
namespace Nietslov.Minors
open Lean.Grind Nietslov.Squares

section
variable {K : Type} [Lean.Grind.Field K]

/-- The minors of one more row, by its entries times those of the others. A
list says which columns take part. -/
def with_row (r : Nat → K) (x : List Bool → K) : List Bool → K
  | [] => 0
  | false :: s => with_row (fun i => r (i + 1)) (fun s => x (false :: s)) s
  | true :: s => r 0 * x (false :: s) - with_row (fun i => r (i + 1)) (fun s => x (true :: s)) s
/-- The transposed map for sums with the weights l. -/
def less_row (l r : Nat → K) (x : List Bool → K) : List Bool → K
  | [] => 0
  | false :: s => less_row (fun i => l (i + 1)) (fun i => r (i + 1)) (fun s => x (false :: s)) s + l 0 * r 0 * x (true :: s)
  | true :: s => 0 - less_row (fun i => l (i + 1)) (fun i => r (i + 1)) (fun s => x (true :: s)) s
def dots (l : Nat → K) (x y : List Bool → K) : Nat → K
  | 0 => x [] * y []
  | n + 1 => dots (fun i => l (i + 1)) (fun s => x (false :: s)) (fun s => y (false :: s)) n
      + l 0 * dots (fun i => l (i + 1)) (fun s => x (true :: s)) (fun s => y (true :: s)) n
def dot (l r q : Nat → K) : Nat → K
  | 0 => 0
  | n + 1 => l 0 * (r 0 * q 0) + dot (fun i => l (i + 1)) (fun i => r (i + 1)) (fun i => q (i + 1)) n
/-- All minors of some rows. No row has the empty one. -/
def minors : List (Nat → K) → List Bool → K
  | [] => fun s => if s.all not then 1 else 0
  | r :: l => with_row r (minors l)

theorem with_row_lin (a b : K) : (s : List Bool) → (r : Nat → K) → (x y : List Bool → K) →
    with_row r (fun s => a * x s + b * y s) s = a * with_row r x s + b * with_row r y s
  | [], _, _, _ => by show (0 : K) = a * 0 + b * 0; grind
  | false :: s, r, x, y => with_row_lin a b s _ (fun s => x (false :: s)) (fun s => y (false :: s))
  | true :: s, r, x, y => by
      have h := with_row_lin a b s (fun i => r (i + 1)) (fun s => x (true :: s)) (fun s => y (true :: s))
      show r 0 * (a * x _ + b * y _) - with_row _ _ s = a * (r 0 * x _ - with_row _ _ s) + b * (r 0 * y _ - with_row _ _ s)
      rw [h]; grind
theorem with_row_sum (a b : K) : (s : List Bool) → (r q : Nat → K) → (x : List Bool → K) →
    with_row (fun i => a * r i + b * q i) x s = a * with_row r x s + b * with_row q x s
  | [], _, _, _ => by show (0 : K) = a * 0 + b * 0; grind
  | false :: s, r, q, x => with_row_sum a b s (fun i => r (i + 1)) (fun i => q (i + 1)) (fun s => x (false :: s))
  | true :: s, r, q, x => by
      have h := with_row_sum a b s (fun i => r (i + 1)) (fun i => q (i + 1)) (fun s => x (true :: s))
      show (a * r 0 + b * q 0) * x _ - with_row _ _ s = a * (r 0 * x _ - with_row _ _ s) + b * (q 0 * x _ - with_row _ _ s)
      rw [h]; grind
theorem with_row_swap : (s : List Bool) → (r q : Nat → K) → (x : List Bool → K) →
    with_row r (with_row q x) s = 0 - with_row q (with_row r x) s
  | [], _, _, _ => by show (0 : K) = 0 - 0; grind
  | false :: s, r, q, x => with_row_swap s (fun i => r (i + 1)) (fun i => q (i + 1)) (fun s => x (false :: s))
  | true :: s, r, q, x => by
      have h := with_row_swap s (fun i => r (i + 1)) (fun i => q (i + 1)) (fun s => x (true :: s))
      have h1 := with_row_lin (q 0) (0 - 1) s (fun i => r (i + 1)) (fun s => x (false :: s)) (with_row (fun i => q (i + 1)) fun s => x (true :: s))
      have h2 := with_row_lin (r 0) (0 - 1) s (fun i => q (i + 1)) (fun s => x (false :: s)) (with_row (fun i => r (i + 1)) fun s => x (true :: s))
      have e1 : (fun s => with_row q x (true :: s)) = fun s => q 0 * x (false :: s) + (0 - 1) * with_row (fun i => q (i + 1)) (fun s => x (true :: s)) s := by
        funext s; show q 0 * x _ - with_row _ _ s = _; grind
      have e2 : (fun s => with_row r x (true :: s)) = fun s => r 0 * x (false :: s) + (0 - 1) * with_row (fun i => r (i + 1)) (fun s => x (true :: s)) s := by
        funext s; show r 0 * x _ - with_row _ _ s = _; grind
      show r 0 * with_row _ _ s - with_row _ (fun s => with_row q x (true :: s)) s = 0 - (q 0 * with_row _ _ s - with_row _ (fun s => with_row r x (true :: s)) s)
      rw [e1, e2, h1, h2, h]
      show r 0 * with_row (fun i => q (i + 1)) (fun s => x (false :: s)) s - (q 0 * with_row (fun i => r (i + 1)) (fun s => x (false :: s)) s + _) = _
      grind
theorem with_row_none (r : Nat → K) (s : List Bool) : with_row r (fun _ => 0) s = 0 := by
  have h := with_row_lin (0 : K) 0 s r (fun _ => 0) (fun _ => 0)
  rw [show (fun _ : List Bool => (0 : K) * 0 + 0 * 0) = fun _ => 0 by funext; grind] at h
  rw [h]; grind

theorem dots_lin (a b : K) : (n : Nat) → (l : Nat → K) → (x y z : List Bool → K) →
    dots l (fun s => a * x s + b * y s) z n = a * dots l x z n + b * dots l y z n
  | 0, _, x, y, z => by show (a * x [] + b * y []) * z [] = a * (x [] * z []) + b * (y [] * z []); grind
  | n + 1, l, x, y, z => by
      have h := dots_lin a b n (fun i => l (i + 1)) (fun s => x (false :: s)) (fun s => y (false :: s)) fun s => z (false :: s)
      have g := dots_lin a b n (fun i => l (i + 1)) (fun s => x (true :: s)) (fun s => y (true :: s)) fun s => z (true :: s)
      show dots _ _ _ n + l 0 * dots _ _ _ n = a * (dots _ _ _ n + l 0 * dots _ _ _ n) + b * (dots _ _ _ n + l 0 * dots _ _ _ n)
      rw [h, g]; grind
theorem dots_swap : (n : Nat) → (l : Nat → K) → (x y : List Bool → K) → dots l x y n = dots l y x n
  | 0, _, x, y => by show x [] * y [] = y [] * x []; grind
  | n + 1, l, x, y => by
      show dots _ _ _ n + l 0 * dots _ _ _ n = dots _ _ _ n + l 0 * dots _ _ _ n
      rw [dots_swap n _ fun s => x (false :: s), dots_swap n _ fun s => x (true :: s)]

/-- One map is the transposed other one. -/
theorem moved : (n : Nat) → (l r : Nat → K) → (x y : List Bool → K) → dots l x (with_row r y) n = dots l (less_row l r x) y n
  | 0, _, _, x, y => by show x [] * 0 = 0 * y []; grind
  | n + 1, l, r, x, y => by
      let l1 := fun i => l (i + 1); let r1 := fun i => r (i + 1)
      let x0 := fun s => x (false :: s); let x1 := fun s => x (true :: s)
      let y0 := fun s => y (false :: s); let y1 := fun s => y (true :: s)
      have h0 := moved n l1 r1 x0 y0
      have h1 := moved n l1 r1 x1 y1
      have e1 : (fun s => with_row r y (true :: s)) = fun s => r 0 * y0 s + (0 - 1) * with_row r1 y1 s := by
        funext s; show r 0 * y _ - with_row _ _ s = _; grind
      have e2 : (fun s => less_row l r x (false :: s)) = fun s => 1 * less_row l1 r1 x0 s + l 0 * r 0 * x1 s := by
        funext s; show less_row _ _ _ s + l 0 * r 0 * x _ = _; grind
      have e3 : (fun s => less_row l r x (true :: s)) = fun s => (0 - 1) * less_row l1 r1 x1 s + 0 * x1 s := by
        funext s; show 0 - less_row _ _ _ s = _; grind
      show dots l1 x0 (with_row r1 y0) n + l 0 * dots l1 x1 (fun s => with_row r y (true :: s)) n
        = dots l1 (fun s => less_row l r x (false :: s)) y0 n + l 0 * dots l1 (fun s => less_row l r x (true :: s)) y1 n
      rw [e1, e2, e3, dots_lin, dots_lin, dots_swap n l1 x1, dots_lin, dots_swap n l1 y0 x1, dots_swap n l1 _ x1, h0, h1]
      grind

/-- What one more row adds to the squares, and what is left without it. -/
theorem squares : (n : Nat) → (l r : Nat → K) → (x : List Bool → K) →
    dots l (with_row r x) (with_row r x) n + dots l (less_row l r x) (less_row l r x) n = dot l r r n * dots l x x n
  | 0, _, _, x => by show (0 : K) * 0 + 0 * 0 = 0 * (x [] * x []); grind
  | n + 1, l, r, x => by
      let l1 := fun i => l (i + 1); let r1 := fun i => r (i + 1)
      let x0 := fun s => x (false :: s); let x1 := fun s => x (true :: s)
      have h0 := squares n l1 r1 x0
      have h1 := squares n l1 r1 x1
      have m := moved n l1 r1 x0 x1
      have e1 : (fun s => with_row r x (true :: s)) = fun s => r 0 * x0 s + (0 - 1) * with_row r1 x1 s := by
        funext s; show r 0 * x _ - with_row _ _ s = _; grind
      have e2 : (fun s => less_row l r x (false :: s)) = fun s => 1 * less_row l1 r1 x0 s + l 0 * r 0 * x1 s := by
        funext s; show less_row _ _ _ s + l 0 * r 0 * x _ = _; grind
      have e3 : (fun s => less_row l r x (true :: s)) = fun s => (0 - 1) * less_row l1 r1 x1 s + 0 * x1 s := by
        funext s; show 0 - less_row _ _ _ s = _; grind
      show (dots l1 (with_row r1 x0) (with_row r1 x0) n + l 0 * dots l1 (fun s => with_row r x (true :: s)) (fun s => with_row r x (true :: s)) n)
        + (dots l1 (fun s => less_row l r x (false :: s)) (fun s => less_row l r x (false :: s)) n
          + l 0 * dots l1 (fun s => less_row l r x (true :: s)) (fun s => less_row l r x (true :: s)) n)
        = (l 0 * (r 0 * r 0) + dot l1 r1 r1 n) * (dots l1 x0 x0 n + l 0 * dots l1 x1 x1 n)
      rw [e1, e2, e3]
      simp only [dots_lin]
      simp only [dots_swap n l1 _ (fun s => _ * _ + _ * _), dots_lin]
      rw [dots_swap n l1 (with_row r1 x1) x0, dots_swap n l1 x1 (less_row l1 r1 x0), m]
      grind

theorem with_row_congr {x y : List Bool → K} : (s : List Bool) → (r : Nat → K) → (∀ t, t.length = s.length → x t = y t) → with_row r x s = with_row r y s
  | [], _, _ => rfl
  | false :: s, r, h => with_row_congr s _ fun t e => h (false :: t) (congrArg (· + 1) e)
  | true :: s, r, h => by
      show r 0 * x _ - with_row _ _ s = r 0 * y _ - with_row _ _ s
      rw [h (false :: s) rfl, with_row_congr s _ fun t e => h (true :: t) (congrArg (· + 1) e)]
theorem dots_congr {l : Nat → K} {x y z : List Bool → K} : (n : Nat) → (∀ s, s.length = n → y s = z s) → dots l x y n = dots l x z n
  | 0, h => by show x [] * y [] = x [] * z []; rw [h [] rfl]
  | n + 1, h => by
      show dots _ _ _ n + l 0 * dots _ _ _ n = dots _ _ _ n + l 0 * dots _ _ _ n
      rw [dots_congr n fun s e => h (false :: s) (congrArg (· + 1) e), dots_congr n fun s e => h (true :: s) (congrArg (· + 1) e)]
theorem less_row_lin (a b : K) : (s : List Bool) → (l r : Nat → K) → (x y : List Bool → K) →
    less_row l r (fun s => a * x s + b * y s) s = a * less_row l r x s + b * less_row l r y s
  | [], _, _, _, _ => by show (0 : K) = a * 0 + b * 0; grind
  | false :: s, l, r, x, y => by
      have h := less_row_lin a b s (fun i => l (i + 1)) (fun i => r (i + 1)) (fun s => x (false :: s)) (fun s => y (false :: s))
      show less_row _ _ _ s + l 0 * r 0 * (a * x _ + b * y _) = a * (less_row _ _ _ s + l 0 * r 0 * x _) + b * (less_row _ _ _ s + l 0 * r 0 * y _)
      rw [h]; grind
  | true :: s, l, r, x, y => by
      have h := less_row_lin a b s (fun i => l (i + 1)) (fun i => r (i + 1)) (fun s => x (true :: s)) (fun s => y (true :: s))
      show 0 - less_row _ _ _ s = a * (0 - less_row _ _ _ s) + b * (0 - less_row _ _ _ s)
      rw [h]; grind

/-- The transposed map meets a row or goes past it. -/
theorem past : (s : List Bool) → (l r q : Nat → K) → (y : List Bool → K) →
    less_row l r (with_row q y) s = dot l r q s.length * y s - with_row q (less_row l r y) s
  | [], _, _, _, y => by show (0 : K) = 0 * y [] - 0; grind
  | false :: s, l, r, q, y => by
      let l1 := fun i => l (i + 1); let r1 := fun i => r (i + 1); let q1 := fun i => q (i + 1)
      let y0 := fun s => y (false :: s); let y1 := fun s => y (true :: s)
      have h := past s l1 r1 q1 y0
      have e : (fun s => less_row l r y (false :: s)) = fun s => 1 * less_row l1 r1 y0 s + l 0 * r 0 * y1 s := by
        funext s; show less_row _ _ _ s + l 0 * r 0 * y _ = _; grind
      show less_row l1 r1 (with_row q1 y0) s + l 0 * r 0 * (q 0 * y0 s - with_row q1 y1 s)
        = (l 0 * (r 0 * q 0) + dot l1 r1 q1 s.length) * y0 s - with_row q1 (fun s => less_row l r y (false :: s)) s
      rw [e, with_row_lin, h]; grind
  | true :: s, l, r, q, y => by
      let l1 := fun i => l (i + 1); let r1 := fun i => r (i + 1); let q1 := fun i => q (i + 1)
      let y0 := fun s => y (false :: s); let y1 := fun s => y (true :: s)
      have h := past s l1 r1 q1 y1
      have e1 : (fun s => with_row q y (true :: s)) = fun s => q 0 * y0 s + (0 - 1) * with_row q1 y1 s := by
        funext s; show q 0 * y _ - with_row _ _ s = _; grind
      have e2 : (fun s => less_row l r y (true :: s)) = fun s => (0 - 1) * less_row l1 r1 y1 s + 0 * y1 s := by
        funext s; show 0 - less_row _ _ _ s = _; grind
      show 0 - less_row l1 r1 (fun s => with_row q y (true :: s)) s
        = (l 0 * (r 0 * q 0) + dot l1 r1 q1 s.length) * y1 s - (q 0 * (less_row l1 r1 y0 s + l 0 * r 0 * y1 s) - with_row q1 (fun s => less_row l r y (true :: s)) s)
      rw [e1, e2, less_row_lin, with_row_lin, h]; grind

/-- The sum over one place after the other, with signs in turn. The rest is
the list without this place. -/
def along (f : Nat → List Nat → K) : List Nat → K
  | [] => 0
  | j :: l => f j l - along (fun k r => f k (j :: r)) l
/-- The determinant of the entries in these rows and columns, by its first row. -/
def table (e : Nat → Nat → K) : List Nat → List Nat → K
  | [] => fun _ => 1
  | i :: l => along fun j r => e i j * table e l r

theorem along_congr : (l : List Nat) → {f g : Nat → List Nat → K} → (∀ j r, r.length + 1 = l.length → f j r = g j r) → along f l = along g l
  | [], _, _, _ => rfl
  | j :: l, f, g, h => by
      show f j l - along _ l = g j l - along _ l
      rw [h j l rfl, along_congr l fun k r e => h k (j :: r) (congrArg (· + 1) e)]
theorem along_with (r : Nat → K) (s : List Bool) (c : Nat → K) : (l : List Nat) → (m : List Nat → List Bool → K) →
    with_row r (fun s => along (fun k r => c k * m r s) l) s = along (fun k q => c k * with_row r (m q) s) l
  | [], _ => with_row_none r s
  | j :: l, m => by
      have e : (fun s => along (fun k r => c k * m r s) (j :: l)) = fun s => c j * m l s + (0 - 1) * along (fun k r => c k * m (j :: r) s) l := by
        funext s; show c j * m l s - along _ l = _; grind
      rw [e, with_row_lin, along_with r s c l fun r => m (j :: r)]
      show _ = c j * with_row r (m l) s - along _ l
      grind
theorem along_dots (w : Nat → K) (x : List Bool → K) (n : Nat) (c : Nat → K) : (l : List Nat) → (m : List Nat → List Bool → K) →
    dots w x (fun s => along (fun k r => c k * m r s) l) n = along (fun k q => c k * dots w x (m q) n) l
  | [], _ => by
      have h := dots_lin 0 0 n w (fun _ => 0) (fun _ => 0) x
      rw [show (fun _ : List Bool => (0 : K) * 0 + 0 * 0) = fun _ => 0 by funext; grind] at h
      show dots w x (fun _ => 0) n = 0
      rw [dots_swap, h]; grind
  | j :: l, m => by
      have e : (fun s => along (fun k r => c k * m r s) (j :: l)) = fun s => c j * m l s + (0 - 1) * along (fun k r => c k * m (j :: r) s) l := by
        funext s; show c j * m l s - along _ l = _; grind
      rw [e, dots_swap, dots_lin, dots_swap n w _ x, dots_swap n w _ x, along_dots w x n c l fun r => m (j :: r)]
      show _ = c j * dots w x (m l) n - along _ l
      grind

theorem less_row_none (c : K) : (s : List Bool) → (l r : Nat → K) → less_row l r (fun s => if s.all not then c else 0) s = 0
  | [], _, _ => rfl
  | false :: s, l, r => by
      have h := less_row_none c s (fun i => l (i + 1)) fun i => r (i + 1)
      show less_row _ _ (fun s => if s.all not then c else 0) s + l 0 * r 0 * 0 = 0
      rw [h]; grind
  | true :: s, l, r => by
      have h := less_row_lin 0 0 s (fun i => l (i + 1)) (fun i => r (i + 1)) (fun _ => 0) (fun _ => 0)
      rw [show (fun _ : List Bool => (0 : K) * 0 + 0 * 0) = fun _ => 0 by funext; grind] at h
      show 0 - less_row _ _ (fun _ => 0) s = 0
      rw [h]; grind
theorem less_row_minors (l r : Nat → K) (q : Nat → Nat → K) : (m : List Nat) → (s : List Bool) →
    less_row l r (minors (m.map q)) s = along (fun j k => dot l r (q j) s.length * minors (k.map q) s) m
  | [], s => less_row_none 1 s l r
  | j :: m, s => by
      show less_row l r (with_row (q j) (minors (m.map q))) s = dot l r (q j) s.length * minors (m.map q) s - along (fun k p => dot l r (q k) s.length * minors ((j :: p).map q) s) m
      rw [past, with_row_congr (y := fun t => along (fun k p => dot l r (q k) s.length * minors (p.map q) t) m) s _ fun t e => by
        rw [less_row_minors l r q m t, e], along_with (q j) s (fun k => dot l r (q k) s.length) m fun p => minors (p.map q)]
      rfl
theorem dots_none (l : Nat → K) : (n : Nat) → dots l (minors []) (minors []) n = 1
  | 0 => by show (1 : K) * 1 = 1; grind
  | n + 1 => by
      have h := dots_none (fun i => l (i + 1)) n
      have g := dots_lin 0 0 n (fun i => l (i + 1)) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      rw [show (fun _ : List Bool => (0 : K) * 0 + 0 * 0) = fun _ => 0 by funext; grind] at g
      show dots _ (minors []) (minors []) n + l 0 * dots _ (fun _ => 0) (fun _ => 0) n = 1
      rw [h, g]; grind
/-- The determinant of all sums of products of rows. -/
theorem gram (l : Nat → K) (r q : Nat → Nat → K) (n : Nat) : (a b : List Nat) → a.length = b.length →
    dots l (minors (a.map r)) (minors (b.map q)) n = table (fun i j => dot l (r i) (q j) n) a b
  | [], [], _ => dots_none l n
  | i :: a, b, h => by
      show dots l (with_row (r i) (minors (a.map r))) (minors (b.map q)) n = along (fun j k => dot l (r i) (q j) n * table _ a k) b
      rw [dots_swap, moved, dots_swap, dots_congr (z := fun s => along (fun j k => dot l (r i) (q j) n * minors (k.map q) s) b) n fun s e => by
        rw [less_row_minors l (r i) q b s, e], along_dots l _ n (fun j => dot l (r i) (q j) n) b fun k => minors (k.map q)]
      exact along_congr b fun j k e => by rw [gram l r q n a k (Nat.succ.inj (h.trans e.symm))]
end

section
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem with_row_self (s : List Bool) (r : Nat → K) (x : List Bool → K) : with_row r (with_row r x) s = 0 := by
  have := with_row_swap s r r x
  have : (0 : K) < 1 := OrderedRing.zero_lt_one
  grind
/-- A row that is there already adds nothing. -/
theorem with_row_again (q : Nat → K) : (l : List (Nat → K)) → q ∈ l → (s : List Bool) → with_row q (minors l) s = 0
  | r :: l, h, s => by
      rcases List.mem_cons.1 h with rfl | h
      · exact with_row_self s _ _
      · have g : with_row q (minors l) = fun _ => 0 := funext (with_row_again q l h)
        show with_row q (with_row r (minors l)) s = 0
        rw [with_row_swap, g, with_row_none]; grind

/-- The multiples of rows that a row gets. -/
def mix : List K → List (Nat → K) → Nat → K
  | u :: us, r :: l => fun i => u * r i + 1 * mix us l i
  | _, _ => fun _ => 0
theorem with_row_mix (x : List (Nat → K)) (s : List Bool) : (us : List K) → (l : List (Nat → K)) → (∀ r, r ∈ l → r ∈ x) → with_row (mix us l) (minors x) s = 0
  | u :: us, r :: l, h => by
      show with_row (fun i => u * r i + 1 * mix us l i) (minors x) s = 0
      rw [with_row_sum, with_row_again r x (h r (List.mem_cons_self ..)) s, with_row_mix x s us l fun q g => h q (List.mem_cons_of_mem _ g)]; grind
  | [], _, _ => zero s (minors x)
  | _ :: _, [], _ => zero s (minors x)
where
  zero (s : List Bool) (x : List Bool → K) : with_row (fun _ => 0) x s = 0 := by
    have h := with_row_sum (0 : K) 0 s (fun _ => 0) (fun _ => 0) x
    rw [show (fun _ : Nat => (0 : K) * 0 + 0 * 0) = fun _ => 0 by funext; grind] at h
    rw [h]; grind

theorem mul_nonneg {a b : K} (h : 0 ≤ a) (g : 0 ≤ b) : 0 ≤ a * b := OrderedRing.mul_nonneg h g
theorem square_nonneg (a : K) : 0 ≤ a * a := by have := OrderedRing.sq_nonneg (a := a); grind
theorem dots_nonneg : (n : Nat) → (l : Nat → K) → (∀ i, 0 ≤ l i) → (x : List Bool → K) → 0 ≤ dots l x x n
  | 0, _, _, x => square_nonneg _
  | n + 1, l, h, x => by
      have h1 := dots_nonneg n (fun i => l (i + 1)) (fun i => h _) fun s => x (false :: s)
      have h2 := mul_nonneg (h 0) (dots_nonneg n (fun i => l (i + 1)) (fun i => h _) fun s => x (true :: s))
      show 0 ≤ dots _ _ _ n + l 0 * dots _ _ _ n
      grind
theorem dot_nonneg : (n : Nat) → (l : Nat → K) → (∀ i, 0 ≤ l i) → (r : Nat → K) → 0 ≤ dot l r r n
  | 0, _, _, _ => Std.IsPreorder.le_refl _
  | n + 1, l, h, r => by
      have h1 := dot_nonneg n (fun i => l (i + 1)) (fun i => h _) fun i => r (i + 1)
      have h2 := mul_nonneg (h 0) (square_nonneg (r 0))
      show 0 ≤ l 0 * (r 0 * r 0) + dot _ _ _ n
      grind
/-- All columns together are one of the minors. -/
theorem all_columns : (n : Nat) → (x : List Bool → K) → x (List.replicate n true) * x (List.replicate n true) ≤ dots (fun _ => 1) x x n
  | 0, _ => Std.IsPreorder.le_refl _
  | n + 1, x => by
      have h1 := all_columns n fun s => x (true :: s)
      have h2 := dots_nonneg n (fun _ => (1 : K)) (fun _ => by have : (0 : K) < 1 := OrderedRing.zero_lt_one; grind) fun s => x (false :: s)
      show x (true :: List.replicate n true) * x (true :: List.replicate n true) ≤ dots (fun _ => 1) (fun s => x (false :: s)) (fun s => x (false :: s)) n + 1 * dots (fun _ => 1) _ _ n
      grind

def total : List K → K
  | [] => 0
  | x :: l => x + total l
def prod : List K → K
  | [] => 1
  | x :: l => x * prod l
/-- A power is above each of its tangents. -/
theorem tangent {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : (n : Nat) → 0 ≤ b ^ n ∧ b ^ n * (((n + 1 : Nat) : K) * a - (n : K) * b) ≤ a ^ (n + 1)
  | 0 => by
      have : (0 : K) < 1 := OrderedRing.zero_lt_one
      rw [Semiring.natCast_succ, Semiring.natCast_zero, Semiring.pow_zero]; constructor <;> grind
  | n + 1 => by
      have ⟨h, g⟩ := tangent ha hb n
      have h1 : 0 ≤ ((n + 1 : Nat) : K) := OrderedRing.natCast_nonneg
      have h2 := mul_nonneg (mul_nonneg h h1) (square_nonneg (a - b))
      have h3 := mul_nonneg ha (show 0 ≤ a ^ (n + 1) - b ^ n * (((n + 1 : Nat) : K) * a - (n : K) * b) by grind)
      rw [Semiring.natCast_succ] at h2 h3
      rw [Semiring.pow_succ, Semiring.natCast_succ (n + 1), Semiring.natCast_succ, Semiring.pow_succ a]
      exact ⟨mul_nonneg h hb, by grind⟩
theorem total_nonneg : (l : List K) → (∀ x, x ∈ l → 0 ≤ x) → 0 ≤ total l
  | [], _ => Std.IsPreorder.le_refl _
  | x :: l, h => by
      have h1 := h x (List.mem_cons_self ..)
      have h2 := total_nonneg l fun y g => h y (List.mem_cons_of_mem _ g)
      show 0 ≤ x + total l
      grind
/-- A product of numbers with this mean, or a lower one. -/
theorem mean : (l : List K) → (t : K) → (∀ x, x ∈ l → 0 ≤ x) → total l ≤ (l.length : K) * t → prod l ≤ t ^ l.length
  | [], t, _, _ => by show (1 : K) ≤ t ^ 0; rw [Semiring.pow_zero]; exact Std.IsPreorder.le_refl _
  | [x], t, _, h => by
      have h : x + 0 ≤ ((0 + 1 : Nat) : K) * t := h
      rw [Semiring.natCast_succ, Semiring.natCast_zero] at h
      show x * 1 ≤ t ^ (0 + 1)
      rw [Semiring.pow_succ, Semiring.pow_zero]; grind
  | x :: y :: l, t, h, g => by
      have hx := h x (List.mem_cons_self ..)
      have hl : ∀ z, z ∈ y :: l → 0 ≤ z := fun z g => h z (List.mem_cons_of_mem _ g)
      have hs := total_nonneg _ hl
      have g : x + total (y :: l) ≤ (((y :: l).length + 1 : Nat) : K) * t := g
      have hn : (0 : K) < ((y :: l).length : Nat) := OrderedRing.pos_natCast_of_pos _ (Nat.succ_pos _)
      have ht : 0 ≤ t := by
        rw [Semiring.natCast_succ] at g
        by_cases h0 : 0 ≤ t
        · exact h0
        · have := mul_nonneg (show 0 ≤ 0 - t by grind) (show 0 ≤ (((y :: l).length : Nat) : K) by grind)
          grind
      -- The mean of the others if this one had all that is left.
      let b := ((((y :: l).length + 1 : Nat) : K) * t - x) / ((y :: l).length : Nat)
      have hb : (((y :: l).length : Nat) : K) * b = (((y :: l).length + 1 : Nat) : K) * t - x := by
        show _ * (_ / _) = _
        have : ((((y :: l).length : Nat) : K)) ≠ 0 := by grind
        grind
      have h0 : 0 ≤ b := by
        by_cases h0 : 0 ≤ b
        · exact h0
        · have := OrderedRing.mul_pos hn (show 0 < 0 - b by grind)
          grind
      have h1 := mean (y :: l) b hl (by grind)
      have ⟨h2, h3⟩ := tangent ht h0 (y :: l).length
      have h4 := mul_nonneg hx (show 0 ≤ b ^ (y :: l).length - prod (y :: l) by grind)
      show x * prod (y :: l) ≤ t ^ ((y :: l).length + 1)
      rw [hb] at h3
      grind

/-- Rows with multiples of the rows after them. -/
def mixed : List (List K) → List (Nat → K) → List (Nat → K)
  | us :: ws, r :: l => (fun i => 1 * r i + 1 * mix us l i) :: mixed ws l
  | _, _ => []
theorem minors_mixed (s : List Bool) : (ws : List (List K)) → (l : List (Nat → K)) → ws.length = l.length → minors (mixed ws l) s = minors l s
  | [], [], _ => rfl
  | us :: ws, r :: l, h => by
      have e : minors (mixed ws l) = minors l := funext fun s => minors_mixed s ws l (Nat.succ.inj h)
      show with_row (fun i => 1 * r i + 1 * mix us l i) (minors (mixed ws l)) s = with_row r (minors l) s
      rw [e, with_row_sum, with_row_mix l s us l fun _ h => h]; grind
/-- The squares of all minors are at most the product of the squares of the rows. -/
theorem minors_le (n : Nat) (w : Nat → K) (hw : ∀ i, 0 ≤ w i) : (d : List K) → (∀ x, x ∈ d → 0 < x) → (l : List (Nat → K)) → d.length = l.length →
    0 ≤ prod (List.zipWith (fun x r => x * dot w r r n) d l) ∧ prod d * dots w (minors l) (minors l) n ≤ prod (List.zipWith (fun x r => x * dot w r r n) d l)
  | [], _, [], _ => by
      have : (0 : K) < 1 := OrderedRing.zero_lt_one
      show 0 ≤ (1 : K) ∧ 1 * dots w (minors []) (minors []) n ≤ 1
      rw [dots_none]; constructor <;> grind
  | x :: d, h, r :: l, e => by
      have ⟨h1, h2⟩ := minors_le n w hw d (fun y g => h y (List.mem_cons_of_mem _ g)) l (Nat.succ.inj e)
      have hx := h x (List.mem_cons_self ..)
      have h3 := mul_nonneg (show 0 ≤ x by grind) (dot_nonneg n w hw r)
      have h4 := squares n w r (minors l)
      have h5 := dots_nonneg n w hw (less_row w r (minors l))
      have h6 : (0 : K) ≤ prod d := le d fun y g => h y (List.mem_cons_of_mem _ g)
      have h7 := mul_nonneg h3 (show 0 ≤ prod (List.zipWith (fun x r => x * dot w r r n) d l) - prod d * dots w (minors l) (minors l) n by grind)
      have h8 := mul_nonneg (mul_nonneg (show 0 ≤ x by grind) h6) h5
      refine ⟨mul_nonneg h3 h1, ?_⟩
      show x * prod d * dots w (with_row r (minors l)) (with_row r (minors l)) n ≤ x * dot w r r n * prod (List.zipWith (fun x r => x * dot w r r n) d l)
      generalize prod (List.zipWith (fun x r => x * dot w r r n) d l) = p at *
      generalize dots w (with_row r (minors l)) (with_row r (minors l)) n = a at *
      generalize dots w (less_row w r (minors l)) (less_row w r (minors l)) n = b at *
      generalize dots w (minors l) (minors l) n = c at *
      generalize dot w r r n = q at *
      generalize prod d = e at *
      have : a = q * c - b := by grind
      subst this
      grind
where
  le : (d : List K) → (∀ x, x ∈ d → 0 < x) → 0 ≤ prod d
    | [], _ => by have : (0 : K) < 1 := OrderedRing.zero_lt_one; show (0 : K) ≤ 1; grind
    | x :: d, h => mul_nonneg (by have := h x (List.mem_cons_self ..); grind) (le d fun y g => h y (List.mem_cons_of_mem _ g))
end

/-- An entry of a row. -/
def entry (l : List Tree) (i : Nat) : Tree := l.getD i (.num 0)
def next {α : Type} (r : Nat → α) (i : Nat) : α := r (i + 1)
def dotTree (l r q : Nat → Tree) : Nat → Tree
  | 0 => .num 0
  | n + 1 => .add (.mul (l 0) (.mul (r 0) (q 0))) (dotTree (next l) (next r) (next q) n)
def mixTree : List Tree → List (Nat → Tree) → Nat → Tree
  | u :: us, r :: l => fun i => .add (.mul u (r i)) (.mul (.num 1) (mixTree us l i))
  | _, _ => fun _ => .num 0
def mixedTree : List (List Tree) → List (Nat → Tree) → List (Nat → Tree)
  | us :: ws, r :: l => (fun i => .add (.mul (.num 1) (r i)) (.mul (.num 1) (mixTree us l i))) :: mixedTree ws l
  | _, _ => []
/-- The sum of the squares of these rows, each with its share. -/
def totalTree (w : Nat → Tree) (n : Nat) : List Tree → List (Nat → Tree) → Tree
  | x :: d, r :: l => .add (.mul x (dotTree w r r n)) (totalTree w n d l)
  | _, _ => .num 0
def prodTree : List Tree → Tree
  | [] => .num 1
  | x :: d => .mul x (prodTree d)
def with_rowTree (r : Nat → Tree) (x : List Bool → Tree) : List Bool → Tree
  | [] => .num 0
  | false :: s => with_rowTree (next r) (fun s => x (false :: s)) s
  | true :: s => .sub (.mul (r 0) (x (false :: s))) (with_rowTree (next r) (fun s => x (true :: s)) s)
def minorsTree : List (Nat → Tree) → List Bool → Tree
  | [] => fun s => if s.all not then .num 1 else .num 0
  | r :: l => with_rowTree r (minorsTree l)
def alongTree (f : Nat → List Nat → Tree) : List Nat → Tree
  | [] => .num 0
  | j :: l => .sub (f j l) (alongTree (fun k r => f k (j :: r)) l)
def tableTree (e : Nat → Nat → Tree) : List Nat → List Nat → Tree
  | [] => fun _ => .num 1
  | i :: l => alongTree fun j r => .mul (e i j) (tableTree e l r)
/-- A number above zero, by its form. -/
def above : Tree → Bool
  | .num n => decide (0 < n)
  | .over t _ => above t
  | _ => false

section
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Lean.Grind.Field K] (c : Nat → K)

theorem zero_val : (Tree.num 0).val c = 0 := run_zero c
theorem one_val : (Tree.num 1).val c = 1 := (number c 1).trans Semiring.natCast_one
noncomputable abbrev vals (r : Nat → Tree) : Nat → K := fun i => (r i).val c

theorem dot_val : (n : Nat) → (l r q : Nat → Tree) → (dotTree l r q n).val c = dot (vals c l) (vals c r) (vals c q) n
  | 0, _, _, _ => zero_val c
  | n + 1, l, r, q => congrArg (fun x => (l 0).val c * ((r 0).val c * (q 0).val c) + x) (dot_val n (next l) (next r) (next q))
theorem mix_val : (us : List Tree) → (l : List (Nat → Tree)) → (i : Nat) → (mixTree us l i).val c = mix (us.map (·.val c)) (l.map (vals c)) i
  | u :: us, r :: l, i => by
      show u.val c * (r i).val c + (Tree.num 1).val c * (mixTree us l i).val c = u.val c * (r i).val c + 1 * mix _ _ i
      rw [mix_val us l i, one_val]
  | [], _, _ => zero_val c
  | _ :: _, [], _ => zero_val c
theorem mixed_val : (ws : List (List Tree)) → (l : List (Nat → Tree)) → (mixedTree ws l).map (vals c) = mixed (ws.map (·.map (·.val c))) (l.map (vals c))
  | us :: ws, r :: l => by
      show vals c _ :: (mixedTree ws l).map (vals c) = _ :: mixed _ _
      rw [mixed_val ws l]; congr 1; funext i
      show (Tree.num 1).val c * (r i).val c + (Tree.num 1).val c * (mixTree us l i).val c = 1 * (r i).val c + 1 * mix _ _ i
      rw [mix_val, one_val]
  | [], _ => rfl
  | _ :: _, [] => rfl
theorem prod_val : (d : List Tree) → (prodTree d).val c = prod (d.map (·.val c))
  | [] => one_val c
  | x :: d => congrArg (x.val c * ·) (prod_val d)
theorem total_val (w : Nat → Tree) (n : Nat) : (d : List Tree) → (l : List (Nat → Tree)) →
    (totalTree w n d l).val c = total (List.zipWith (fun x r => x * dot (vals c w) r r n) (d.map (·.val c)) (l.map (vals c)))
  | x :: d, r :: l => by
      show x.val c * (dotTree w r r n).val c + (totalTree w n d l).val c = x.val c * dot _ _ _ n + total _
      rw [dot_val, total_val w n d l]
  | [], _ => zero_val c
  | _ :: _, [] => zero_val c
theorem with_row_val : (s : List Bool) → (r : Nat → Tree) → (x : List Bool → Tree) → (with_rowTree r x s).val c = with_row (vals c r) (fun s => (x s).val c) s
  | [], _, _ => zero_val c
  | false :: s, r, x => with_row_val s (next r) fun s => x (false :: s)
  | true :: s, r, x => congrArg (fun y => (r 0).val c * (x (false :: s)).val c - y) (with_row_val s (next r) fun s => x (true :: s))
theorem minors_val : (l : List (Nat → Tree)) → (s : List Bool) → (minorsTree l s).val c = minors (l.map (vals c)) s
  | [], s => by
      show (if s.all not then Tree.num 1 else .num 0).val c = if s.all not then 1 else 0
      split
      · exact one_val c
      · exact zero_val c
  | r :: l, s => by
      show (with_rowTree r (minorsTree l) s).val c = with_row (vals c r) (minors _) s
      rw [with_row_val, show (fun s => (minorsTree l s).val c) = minors (l.map (vals c)) from funext (minors_val l)]
theorem along_val : (l : List Nat) → (f : Nat → List Nat → Tree) → (alongTree f l).val c = along (fun j r => (f j r).val c) l
  | [], _ => zero_val c
  | j :: l, f => congrArg (fun y => (f j l).val c - y) (along_val l fun k r => f k (j :: r))
theorem table_val (e : Nat → Nat → Tree) : (a b : List Nat) → (tableTree e a b).val c = table (fun i j => (e i j).val c) a b
  | [], _ => one_val c
  | i :: a, b => by
      show (alongTree _ b).val c = along _ b
      rw [along_val]
      exact along_congr b fun j r _ => congrArg ((e i j).val c * ·) (table_val e a r)
end

section
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] [IsCharP K 0]

theorem above_val (c : Nat → K) : (t : Tree) → above t = true → 0 < t.val c
  | .num n, h => by
      have h : 0 < n := of_decide_eq_true h
      obtain ⟨m, rfl⟩ : ∃ m : Nat, n = ((m + 1 : Nat) : Int) := ⟨n.toNat - 1, by omega⟩
      exact denote_pos m
  | .over t n, h => by
      have g := above_val c t h
      have e : ((t.by * (n + 1) : Nat) : K) * (Tree.over t n).val c = (t.by : K) * t.val c := ((Tree.over t n).clear c).symm.trans (t.clear c)
      have h1 : (0 : K) < (t.by : K) := OrderedRing.pos_natCast_of_pos _ t.by_pos
      have h2 : (0 : K) < ((t.by * (n + 1) : Nat) : K) := OrderedRing.pos_natCast_of_pos _ (Nat.mul_pos t.by_pos (Nat.succ_pos n))
      have h3 := mul_pos h1 g
      by_cases h0 : 0 < (Tree.over t n).val c
      · exact h0
      · have := mul_nonneg (show 0 ≤ ((t.by * (n + 1) : Nat) : K) by grind) (show 0 ≤ 0 - (Tree.over t n).val c by grind)
        grind
theorem mixed_length : (ws : List (List K)) → (l : List (Nat → K)) → ws.length = l.length → (mixed ws l).length = l.length
  | [], [], _ => rfl
  | _ :: ws, _ :: l, h => congrArg (· + 1) (mixed_length ws l (Nat.succ.inj h))
theorem zip_nonneg (n : Nat) (w : Nat → K) (hw : ∀ i, 0 ≤ w i) : (d : List K) → (∀ x, x ∈ d → 0 < x) → (l : List (Nat → K)) →
    ∀ x, x ∈ List.zipWith (fun x r => x * dot w r r n) d l → 0 ≤ x
  | y :: d, h, r :: l, x, g => by
      rcases List.mem_cons.1 g with rfl | g
      · exact mul_nonneg (by have := h y (List.mem_cons_self ..); grind) (dot_nonneg n w hw r)
      · exact zip_nonneg n w hw d (fun z g => h z (List.mem_cons_of_mem _ g)) l x g
/-- What the rows give at most, if their mean is known. -/
theorem shares (c : Nat → K) (w : Nat → Tree) (hw : ∀ i, 0 ≤ (w i).val c) (d : List Tree) (hd : d.all above = true) (ws : List (List Tree)) (l : List (Nat → Tree))
    (h1 : ws.length = l.length) (h2 : d.length = l.length) (n : Nat) (t : Tree)
    (h : 0 ≤ (Tree.sub (.mul (.num (l.length : Nat)) t) (totalTree w n d (mixedTree ws l))).val c) :
    (prodTree d).val c * dots (vals c w) (minors (l.map (vals c))) (minors (l.map (vals c))) n ≤ t.val c ^ l.length := by
  have hd : ∀ x, x ∈ d.map (·.val c) → 0 < x := fun x g => by
    obtain ⟨y, g1, rfl⟩ := List.mem_map.1 g
    exact above_val c y (List.all_eq_true.1 hd y g1)
  have l1 : (ws.map (·.map (·.val c))).length = (l.map (vals c)).length := by simpa using h1
  have l2 := mixed_length _ _ l1
  have e : minors _ = minors _ := funext fun s => minors_mixed s _ _ l1
  have g := (minors_le n (vals c w) hw _ hd (mixed (ws.map (·.map (·.val c))) (l.map (vals c))) (by rw [l2]; simpa using h2)).2
  have l3 : (List.zipWith (fun x r => x * dot (vals c w) r r n) (d.map (·.val c)) (mixed (ws.map (·.map (·.val c))) (l.map (vals c)))).length = l.length := by
    rw [List.length_zipWith, l2]; simp [h2]
  have m := mean _ (t.val c) (zip_nonneg n (vals c w) hw _ hd (mixed (ws.map (·.map (·.val c))) (l.map (vals c)))) (by
    have h : 0 ≤ (Tree.num (l.length : Nat)).val c * t.val c - (totalTree w n d (mixedTree ws l)).val c := h
    have e : (Tree.num (l.length : Nat)).val c = (l.length : K) := number c l.length
    rw [e, total_val, mixed_val] at h
    rw [l3]; grind)
  rw [e] at g
  rw [l3] at m
  rw [prod_val]
  exact Std.IsPreorder.le_trans _ _ _ g m
theorem entry_nonneg (c : Nat → K) : (w : List Tree) → w.all above = true → (i : Nat) → 0 ≤ (entry w i).val c
  | [], _, _ => by show 0 ≤ (Tree.num 0).val c; rw [zero_val]; exact Std.IsPreorder.le_refl _
  | t :: w, h, 0 => by have := above_val c t (Bool.and_eq_true_iff.1 h).1; show 0 ≤ t.val c; grind
  | _ :: w, h, i + 1 => entry_nonneg c w (Bool.and_eq_true_iff.1 h).2 i
theorem along_mem : (l : List Nat) → {f g : Nat → List Nat → K} → (∀ j r, j ∈ l → (∀ k, k ∈ r → k ∈ l) → f j r = g j r) → along f l = along g l
  | [], _, _, _ => rfl
  | j :: l, f, g, h => by
      show f j l - along _ l = g j l - along _ l
      rw [h j l (List.mem_cons_self ..) fun k g => List.mem_cons_of_mem _ g, along_mem l fun k r h1 h2 => h k (j :: r) (List.mem_cons_of_mem _ h1) fun p g => by
        rcases List.mem_cons.1 g with rfl | g
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (h2 p g)]
theorem table_congr {e f : Nat → Nat → K} : (a b : List Nat) → (∀ i, i ∈ a → ∀ j, j ∈ b → e i j = f i j) → table e a b = table f a b
  | [], _, _ => rfl
  | i :: a, b, h => along_mem b fun j r h1 h2 => by
      rw [h i (List.mem_cons_self ..) j h1, table_congr a r fun k g p q => h k (List.mem_cons_of_mem _ g) p (h2 p q)]
theorem all_pos : (d : List K) → (∀ x, x ∈ d → 0 < x) → 0 < prod d
  | [], _ => OrderedRing.zero_lt_one
  | x :: d, h => mul_pos (h x (List.mem_cons_self ..)) (all_pos d fun y g => h y (List.mem_cons_of_mem _ g))
theorem one_nonneg (c : Nat → K) : 0 ≤ (Tree.num 1).val c := by
  rw [one_val]; exact Std.le_of_lt OrderedRing.zero_lt_one
theorem prod_pos (c : Nat → K) (d : List Tree) (hd : d.all above = true) : 0 < (prodTree d).val c := by
  rw [prod_val]
  exact all_pos _ fun x g => by obtain ⟨y, g1, rfl⟩ := List.mem_map.1 g; exact above_val c y (List.all_eq_true.1 hd y g1)
theorem same_val (c : Nat → K) (a b : Tree) {B : Nat} (e : check [] [] (.sub a b) B 0 [] [] = true) : a.val c = b.val c := by
  have h : a.val c - b.val c = 0 := vanish c [] _ B 0 [] e no_rows
  grind
/-- The divided bound on a power. -/
theorem share {a b p v : K} (hp : 0 < p) (h : p * a ≤ b) (hv : 0 ≤ p * v - b) : a ≤ v := by
  by_cases g : a ≤ v
  · exact g
  · have := mul_pos hp (show 0 < a - v by grind)
    grind

/-- A table with a bound on a weighted sum. The weights are the squares of `mixes`, each with its
share in `scales`. -/
structure Table where
  /-- The entries of each row, or the forms that it is made of. -/
  lines : List (List Tree)
  mixes : List (List Tree)
  scales : List Tree
  /-- The determinant, with unknowns for the entries. -/
  whole : Tree
  /-- The bound on the sum over the number of rows, and what follows for the determinant. -/
  mean : Tree
  top : Tree
def Table.size (T : Table) : Nat := T.lines.length
def Table.fits (T : Table) : Bool := T.scales.all above && (Nat.beq T.mixes.length T.size && Nat.beq T.scales.length T.size)
/-- What the sum leaves below its bound. -/
def Table.rest (T : Table) (w : Nat → Tree) (n : Nat) : Tree :=
  .sub (.mul (.num (T.size : Nat)) T.mean) (totalTree w n T.scales (mixedTree T.mixes (T.lines.map entry)))
def Table.room (T : Table) : Tree := .sub (.mul (prodTree T.scales) T.top) (.pow T.mean T.size)
/-- Expressions for the unknowns, by their number. -/
def among (e : List Tree) (i : Nat) : Tree := e.getD i (.num 0)
/-- Entry i, j is the sum of the products of the forms that rows i and j have, with the weights w. -/
noncomputable def Table.formed (T : Table) (e w : List Tree) (B : Nat) : Bool :=
  w.all above && (List.range T.size).all fun i => (List.range T.size).all fun j =>
    check [] [] (.sub (among e (i * T.size + j)) (dotTree (entry w) (entry (T.lines.getD i [])) (entry (T.lines.getD j [])) w.length)) B 0 [] []

variable (T : Table) (c : Nat → K) (e : List Tree) {B : Nat} (hT : T.fits = true)
include hT
theorem Table.lengths : T.scales.all above = true ∧ T.mixes.length = T.lines.length ∧ T.scales.length = T.lines.length := by
  have h := Bool.and_eq_true_iff.1 hT
  have g := Bool.and_eq_true_iff.1 h.2
  exact ⟨h.1, Nat.eq_of_beq_eq_true g.1, Nat.eq_of_beq_eq_true g.2⟩
/-- The square of a determinant. -/
theorem Table.square (ha : check [] [] (.sub (minorsTree (T.lines.map entry) (List.replicate T.size true)) T.whole) B 0 [] [] = true)
    (h : 0 ≤ ((T.rest (fun _ => .num 1) T.size).at (among e)).val c) (hv : 0 ≤ (T.room.at (among e)).val c) :
    (T.whole.at (among e)).val c * (T.whole.at (among e)).val c ≤ (T.top.at (among e)).val c := by
  obtain ⟨hd, h1, h2⟩ := T.lengths hT
  rw [at_val] at h hv ⊢
  rw [at_val]
  generalize (fun v => (among e v).val c) = x at h hv ⊢
  have one : vals x (fun _ => Tree.num 1) = fun _ => (1 : K) := funext fun _ => one_val x
  have hp : (T.lines.map entry).length = T.lines.length := List.length_map ..
  have g := shares x (fun _ => .num 1) (fun _ => one_nonneg x) T.scales hd T.mixes (T.lines.map entry)
    (h1.trans hp.symm) (h2.trans hp.symm) T.lines.length T.mean (by rw [hp]; exact h)
  have m := all_columns T.lines.length (minors ((T.lines.map entry).map (vals x)))
  have ha : _ = T.whole.val x := same_val x _ _ ha
  rw [← minors_val, show (minorsTree (T.lines.map entry) (List.replicate T.lines.length true)).val x = T.whole.val x from ha] at m
  rw [one, hp] at g
  have p := prod_pos x T.scales hd
  have h3 := mul_nonneg (show 0 ≤ (prodTree T.scales).val x by grind)
    (show 0 ≤ dots (fun _ => 1) (minors ((T.lines.map entry).map (vals x))) (minors ((T.lines.map entry).map (vals x))) T.lines.length - T.whole.val x * T.whole.val x by grind)
  exact share p (show (prodTree T.scales).val x * (T.whole.val x * T.whole.val x) ≤ T.mean.val x ^ T.lines.length by grind) hv
/-- The determinant of a table that is a sum of products of rows. -/
theorem Table.products (w : List Tree) {M : Nat} (hx : T.formed e w M = true)
    (ha : check [] [] (.sub (tableTree (fun i j => .var (i * T.size + j)) (List.range T.size) (List.range T.size)) T.whole) B 0 [] [] = true)
    (h : 0 ≤ (T.rest (entry w) w.length).val c) (hv : 0 ≤ T.room.val c) :
    0 ≤ (T.whole.at (among e)).val c ∧ (T.whole.at (among e)).val c ≤ T.top.val c := by
  obtain ⟨hd, h1, h2⟩ := T.lengths hT
  obtain ⟨hw, hx⟩ := Bool.and_eq_true_iff.1 hx
  rw [at_val]
  have ha := same_val (fun v => (among e v).val c) _ _ ha
  have hp : (T.lines.map entry).length = T.lines.length := List.length_map ..
  have r : (T.lines.map entry).map (vals c) = (List.range T.lines.length).map fun i => vals c (entry (T.lines.getD i [])) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have : i < T.lines.length := by simpa using h1
      simp [List.getD, this]
  have g := shares c (entry w) (entry_nonneg c w hw) T.scales hd T.mixes (T.lines.map entry) (h1.trans hp.symm) (h2.trans hp.symm) w.length T.mean (by rw [hp]; exact h)
  have p := dots_nonneg w.length (vals c (entry w)) (entry_nonneg c w hw) (minors ((T.lines.map entry).map (vals c)))
  have z : dots (vals c (entry w)) (minors ((T.lines.map entry).map (vals c))) (minors ((T.lines.map entry).map (vals c))) w.length
      = T.whole.val fun v => (among e v).val c := by
    rw [r, gram _ _ _ _ _ _ rfl, ← ha, table_val]
    refine table_congr _ _ fun i hi j hj => ?_
    have := same_val c _ _ (List.all_eq_true.1 (List.all_eq_true.1 hx i hi) j hj)
    rw [dot_val] at this
    exact this.symm
  rw [z] at g p
  rw [hp] at g
  exact ⟨p, share (prod_pos c T.scales hd) g hv⟩
end
end Nietslov.Minors
