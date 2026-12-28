/-! Unknowns with a fixed sum between two ends. A sum of multiples of their
elementary symmetric sums is of degree one in the product of any two of them,
once their sum is fixed. So it falls if these two move together, or else if they
move apart until one is at an end. In finitely many such steps all unknowns are at
the ends or share one value. -/
namespace Nietslov.Levels
open Nietslov.Squares
open Lean.Grind

section
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Lean.Grind.Field K]

/-- The multiples for the other unknowns once one has this value. -/
def step (x : K) (c : Nat → K) (j : Nat) : K := c j + x * c (j + 1)
def absorb : List K → (Nat → K) → Nat → K
  | [], c => c
  | x :: xs, c => absorb xs (step x c)
/-- The sum of these multiples of the elementary symmetric sums. -/
def total (xs : List K) (c : Nat → K) : K := absorb xs c 0
def sum : List K → K
  | [] => 0
  | x :: xs => x + sum xs

theorem step_comm (x y : K) (c : Nat → K) : step x (step y c) = step y (step x c) := by
  funext j; simp only [step]; grind
theorem absorb_add (t : K) : (xs : List K) → (c d : Nat → K) →
    absorb xs (fun j => c j + t * d j) = fun j => absorb xs c j + t * absorb xs d j
  | [], _, _ => rfl
  | x :: xs, c, d => by
      show absorb xs _ = fun j => absorb xs (step x c) j + t * absorb xs (step x d) j
      rw [← absorb_add t xs, show step x (fun j => c j + t * d j) = fun j => step x c j + t * step x d j by funext j; simp only [step]; grind]
theorem absorb_append : (xs ys : List K) → (c : Nat → K) → absorb (xs ++ ys) c = absorb ys (absorb xs c)
  | [], _, _ => rfl
  | x :: xs, ys, c => absorb_append xs ys (step x c)
theorem absorb_perm {xs ys : List K} (h : xs.Perm ys) : (c : Nat → K) → absorb xs c = absorb ys c := by
  induction h with
  | nil => exact fun _ => rfl
  | cons x _ ih => exact fun c => ih (step x c)
  | swap x y l => exact fun c => congrArg (absorb l) (step_comm x y c)
  | trans _ _ g h => exact fun c => (g c).trans (h c)
theorem sum_append : (xs ys : List K) → sum (xs ++ ys) = sum xs + sum ys
  | [], ys => by show sum ys = 0 + sum ys; grind
  | x :: xs, ys => by show x + sum (xs ++ ys) = x + sum xs + sum ys; rw [sum_append xs ys]; grind
theorem sum_perm {xs ys : List K} (h : xs.Perm ys) : sum xs = sum ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (x + ·) ih
  | swap x y l => show y + (x + sum l) = x + (y + sum l); grind
  | trans _ _ g h => exact g.trans h
theorem sum_less (M : K) : (xs : List K) → sum (xs.map (· - M)) = sum xs - (xs.length : K) * M
  | [] => by show (0 : K) = 0 - ((0 : Nat) : K) * M; grind
  | x :: xs => by
      show x - M + sum (xs.map (· - M)) = x + sum xs - ((xs.length + 1 : Nat) : K) * M
      rw [sum_less M xs, Semiring.natCast_add]; grind
theorem sum_times (t M : K) : (xs : List K) → sum (xs.map fun y => t * (y - M)) = t * sum (xs.map (· - M))
  | [] => by show (0 : K) = t * 0; grind
  | x :: xs => by
      show t * (x - M) + sum (xs.map fun y => t * (y - M)) = t * (x - M + sum (xs.map (· - M)))
      rw [sum_times t M xs]; grind
/-- Two unknowns with the same sum change the whole like their product. -/
theorem pair {x y u v : K} (h : x + y = u + v) (c : Nat → K) (zs : List K) :
    total (x :: y :: zs) c = total (u :: v :: zs) c + (x * y - u * v) * total zs fun j => c (j + 2) := by
  have e : step y (step x c) = fun j => step v (step u c) j + (x * y - u * v) * c (j + 2) := by
    funext j; simp only [step]; grind
  show absorb zs (step y (step x c)) 0 = _
  rw [e, absorb_add]; rfl

variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]
theorem one_above (f : K → K) : (y : K) → (ys : List K) → 0 ≤ sum ((y :: ys).map f) → ∃ z ∈ y :: ys, 0 ≤ f z
  | y, [], h => ⟨y, .head _, by have h : 0 ≤ f y + 0 := h; grind⟩
  | y, x :: xs, h => by
      by_cases g : 0 ≤ f y
      · exact ⟨y, .head _, g⟩
      · have h : 0 ≤ f y + sum ((x :: xs).map f) := h
        have ⟨z, m, e⟩ := one_above f x xs (by grind)
        exact ⟨z, .tail _ m, e⟩

/-- The mean of all unknowns is no worse for all of them, or one of them can
go to an end. -/
theorem closer {l h M : K} (hl : l ≤ M) (hh : M ≤ h) : (n : Nat) → (c : Nat → K) → (xs : List K) → xs.length = n →
    (∀ x ∈ xs, l ≤ x ∧ x ≤ h) → sum (xs.map (· - M)) = 0 →
    total (List.replicate n M) c ≤ total xs c ∨ ∃ e ys, (e = l ∨ e = h) ∧ ys.length + 1 = n ∧
      (∀ y ∈ ys, l ≤ y ∧ y ≤ h) ∧ e + sum ys = sum xs ∧ total (e :: ys) c ≤ total xs c
  | 0, c, [], _, _, _ => .inl (Std.IsPreorder.le_refl _)
  | n + 1, c, [x], hn, _, hs => by
      have hs : x - M + 0 = 0 := hs
      have : x = M := by grind
      have : n = 0 := by simpa using hn.symm
      subst x n; exact .inl (Std.IsPreorder.le_refl _)
  | n + 1, c, x :: y :: ys, hn, hr, hs => by
      have hs : x - M + sum ((y :: ys).map (· - M)) = 0 := hs
      have ⟨z, hz, g⟩ := one_above (fun z => (M - x) * (z - M)) y ys (by
        rw [sum_times, show sum ((y :: ys).map (· - M)) = M - x by grind, ← Semiring.pow_two]; exact OrderedRing.sq_nonneg)
      obtain ⟨s, t, e⟩ := List.append_of_mem hz
      have p : (x :: y :: ys).Perm (x :: z :: (s ++ t)) := by rw [e]; exact List.perm_middle.cons x
      have hx := hr x (.head _)
      have hz := hr z (.tail _ hz)
      have hr : ∀ u ∈ s ++ t, l ≤ u ∧ u ≤ h := fun u m => hr u (p.mem_iff.2 (.tail _ (.tail _ m)))
      have hn : (s ++ t).length + 1 = n := by have := p.length_eq; simp only [List.length_cons] at this hn; omega
      have hs : sum ((s ++ t).map (· - M)) = 2 * M - x - z := by
        have q := sum_perm (p.map (· - M))
        have q : x - M + sum ((y :: ys).map (· - M)) = x - M + (z - M + sum ((s ++ t).map (· - M))) := q
        grind
      rw [show total (x :: y :: ys) c = total (x :: z :: (s ++ t)) c from congrFun (absorb_perm p c) 0, sum_perm p]
      have ins : ∀ u, l ≤ u ∧ u ≤ h → ∀ y ∈ u :: (s ++ t), l ≤ y ∧ y ≤ h := fun u hu y hy => by
        cases hy with
        | head => exact hu
        | tail _ m => exact hr y m
      by_cases b : 0 ≤ total (s ++ t) fun j => c (j + 2)
      · right
        by_cases w : x + z - l ≤ h
        · refine ⟨l, (x + z - l) :: (s ++ t), .inl rfl, hn ▸ rfl, ins _ ⟨by grind, w⟩, ?_, ?_⟩
          · show l + (x + z - l + sum (s ++ t)) = x + (z + sum (s ++ t)); grind
          · have q := pair (show x + z = l + (x + z - l) by grind) c (s ++ t)
            have r : 0 ≤ (x - l) * (z - l) := OrderedRing.mul_nonneg (by grind) (by grind)
            have r := OrderedRing.mul_nonneg r b
            grind
        · refine ⟨h, (x + z - h) :: (s ++ t), .inr rfl, hn ▸ rfl, ins _ ⟨by grind, by grind⟩, ?_, ?_⟩
          · show h + (x + z - h + sum (s ++ t)) = x + (z + sum (s ++ t)); grind
          · have q := pair (show x + z = h + (x + z - h) by grind) c (s ++ t)
            have r : 0 ≤ (h - x) * (h - z) := OrderedRing.mul_nonneg (by grind) (by grind)
            have r := OrderedRing.mul_nonneg r b
            grind
      · have q := pair (show x + z = M + (x + z - M) by grind) c (s ++ t)
        have r := OrderedRing.mul_nonneg g (show 0 ≤ - total (s ++ t) fun j => c (j + 2) by grind)
        have le : total (M :: (x + z - M) :: (s ++ t)) c ≤ total (x :: z :: (s ++ t)) c := by grind
        have ih := closer hl hh n (step M c) ((x + z - M) :: (s ++ t)) hn (ins _ (by
          rcases OrderedRing.mul_nonneg_iff.1 g with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> grind))
          (by show x + z - M - M + sum ((s ++ t).map (· - M)) = 0; grind)
        rcases ih with ih | ⟨e, ys, he, hy, ry, sy, ty⟩
        · exact .inl (Std.IsPreorder.le_trans _ _ _ ih le)
        · refine .inr ⟨e, M :: ys, he, congrArg (· + 1) hy, ?_, ?_, ?_⟩
          · intro u hu
            cases hu with
            | head => exact ⟨hl, hh⟩
            | tail _ m => exact ry u m
          · have sy : e + sum ys = x + z - M + sum (s ++ t) := sy
            show e + (M + sum ys) = x + (z + sum (s ++ t)); grind
          · rw [show total (e :: M :: ys) c = total (M :: e :: ys) c from congrArg (absorb ys · 0) (step_comm M e c)]
            exact Std.IsPreorder.le_trans _ _ _ ty le
theorem sum_replicate (x : K) : (n : Nat) → sum (List.replicate n x) = (n : K) * x
  | 0 => by show (0 : K) = ((0 : Nat) : K) * x; grind
  | n + 1 => by show x + sum (List.replicate n x) = ((n + 1 : Nat) : K) * x; rw [sum_replicate x n, Semiring.natCast_add]; grind
/-- Unknowns at the ends or with one common value are no worse. -/
theorem reached {l h : K} : (n : Nat) → (c : Nat → K) → (xs : List K) → xs.length = n →
    (∀ x ∈ xs, l ≤ x ∧ x ≤ h) → ∃ a b k m, a + b + k = n ∧ (k = 0 ∨ l ≤ m ∧ m ≤ h) ∧
      sum (List.replicate a l ++ (List.replicate b h ++ List.replicate k m)) = sum xs ∧
      total (List.replicate a l ++ (List.replicate b h ++ List.replicate k m)) c ≤ total xs c
  | 0, c, [], _, _ => ⟨0, 0, 0, l, rfl, .inl rfl, rfl, Std.IsPreorder.le_refl _⟩
  | n + 1, c, x :: xs, hn, hr => by
      have z : (0 : K) < ((n + 1 : Nat) : K) := OrderedRing.pos_natCast_of_pos _ (Nat.succ_pos n)
      have hs : sum ((x :: xs).map (· - sum (x :: xs) / ((n + 1 : Nat) : K))) = 0 := by
        rw [sum_less, hn]; grind
      generalize sum (x :: xs) / ((n + 1 : Nat) : K) = M at hs
      have ⟨y, hy, g⟩ := one_above (fun y => -1 * (y - M)) x xs (by rw [sum_times, hs]; grind)
      have ⟨w, hw, e⟩ := one_above (fun y => 1 * (y - M)) x xs (by rw [sum_times, hs]; grind)
      have hl : l ≤ M := by have := hr y hy; grind
      have hh : M ≤ h := by have := hr w hw; grind
      rcases closer hl hh (n + 1) c (x :: xs) hn hr hs with g | ⟨e, ys, he, hy, ry, sy, ty⟩
      · refine ⟨0, 0, n + 1, M, by omega, .inr ⟨hl, hh⟩, ?_, g⟩
        show sum (List.replicate (n + 1) M) = _
        rw [sum_less, hn] at hs; rw [sum_replicate]; grind
      · have ⟨a, b, k, m, hk, hm, sm, tm⟩ := reached n (step e c) ys (by omega) ry
        have tm := Std.IsPreorder.le_trans _ _ _ tm ty
        rcases he with rfl | rfl
        · exact ⟨a + 1, b, k, m, by omega, hm, (congrArg (e + ·) sm).trans sy, tm⟩
        · have p : (List.replicate a l ++ (List.replicate (b + 1) e ++ List.replicate k m)).Perm
              (e :: (List.replicate a l ++ (List.replicate b e ++ List.replicate k m))) := List.perm_middle
          exact ⟨a, b + 1, k, m, by omega, hm, (sum_perm p).trans ((congrArg (e + ·) sm).trans sy), by rw [total, absorb_perm p]; exact tm⟩
end

/-- The same with whole numbers: y times each multiple and x times the next. -/
def take (x y : Int) : List Int → List Int
  | a :: b :: l => (y * a + x * b) :: take x y (b :: l)
  | [a] => [y * a]
  | [] => []
def takes (x y : Int) : Nat → List Int → List Int
  | 0, l => l
  | n + 1, l => takes x y n (take x y l)
def sumTree : List Tree → Tree
  | [] => .num 0
  | x :: l => .add x (sumTree l)
/-- a + x * b, without zeros. -/
def plus (a x b : Tree) : Tree := match b with
  | .num 0 => a
  | b => match a with
    | .num 0 => .mul x b
    | a => .add a (.mul x b)
def stepTree (x : Tree) : List Tree → List Tree
  | a :: b :: l => plus a x b :: stepTree x (b :: l)
  | l => l
def totalTree : List Tree → List Tree → Tree
  | [], l => l.getD 0 (.num 0)
  | x :: xs, l => totalTree xs (stepTree x l)

/-- Unknowns with a whole sum between two whole ends, and whole multiples of
their elementary symmetric sums that add up to `best` or more. -/
structure Few where
  unknowns : List Tree
  low : Int
  high : Int
  sum : Int
  parts : List Int
  best : Int
namespace Few
variable (F : Few)
/-- With a at the lower end, b at the upper end and one value for all others,
unless that is not between them. -/
def holds (a b k : Nat) : Bool :=
  let m := F.sum - a * F.low - b * F.high
  !(decide (k * F.low ≤ m) && decide (m ≤ k * F.high)) ||
    decide (F.best * ((k ^ k : Nat) : Int) ≤ (takes m k k (takes F.high 1 b (takes F.low 1 a F.parts))).getD 0 0)
def fits : Bool :=
  (List.range (F.unknowns.length + 1)).all fun a =>
    (List.range (F.unknowns.length + 1 - a)).all fun b => F.holds a b (F.unknowns.length - a - b)
def whole : Tree := .sub (sumTree F.unknowns) (.num F.sum)
def gap : Tree := .sub (totalTree F.unknowns (F.parts.map .num)) (.num F.best)
end Few

section
open Lean.Grind.CommRing
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Lean.Grind.Field K] (c : Nat → K)
noncomputable def read (l : List Tree) (j : Nat) : K := (l.getD j (.num 0)).val c
theorem none : (Tree.num 0).val c = 0 := (denoteInt_eq 0).trans Ring.intCast_zero
theorem plus_val (a x b : Tree) : (plus a x b).val c = a.val c + x.val c * b.val c := by
  unfold plus
  split
  · rw [none]; grind
  · split
    · rw [none]; show x.val c * _ = _; grind
    · rfl
theorem step_val (x : Tree) : (l : List Tree) → (j : Nat) → read c (stepTree x l) j = step (x.val c) (read c l) j
  | [], j => by show (Tree.num 0).val c = (Tree.num 0).val c + x.val c * (Tree.num 0).val c; rw [none]; grind
  | [a], 0 => by show a.val c = a.val c + x.val c * (Tree.num 0).val c; rw [none]; grind
  | [a], j + 1 => by show (Tree.num 0).val c = (Tree.num 0).val c + x.val c * (Tree.num 0).val c; rw [none]; grind
  | a :: b :: l, 0 => plus_val c a x b
  | a :: b :: l, j + 1 => step_val x (b :: l) j
theorem total_val : (xs l : List Tree) → (totalTree xs l).val c = total (xs.map (·.val c)) (read c l)
  | [], _ => rfl
  | x :: xs, l => by
      show (totalTree xs (stepTree x l)).val c = total (xs.map (·.val c)) (step (x.val c) (read c l))
      rw [total_val xs, show read c (stepTree x l) = step (x.val c) (read c l) from funext (step_val c x l)]
theorem sum_val : (xs : List Tree) → (sumTree xs).val c = sum (xs.map (·.val c))
  | [] => none c
  | x :: xs => congrArg (x.val c + ·) (sum_val xs)
def cast (l : List Int) (j : Nat) : K := ((l.getD j 0 : Int) : K)
theorem read_cast : (l : List Int) → (j : Nat) → read c (l.map .num) j = cast l j
  | [], _ => denoteInt_eq 0
  | a :: _, 0 => denoteInt_eq a
  | _ :: l, j + 1 => read_cast l j
theorem take_cast (x y : Int) : (l : List Int) → (j : Nat) → (cast (take x y l) j : K) = y * cast l j + x * cast l (j + 1)
  | [], j => by show ((0 : Int) : K) = y * ((0 : Int) : K) + x * ((0 : Int) : K); rw [Ring.intCast_zero]; grind
  | [a], 0 => by show ((y * a : Int) : K) = y * (a : K) + x * ((0 : Int) : K); rw [Ring.intCast_zero, Ring.intCast_mul]; grind
  | [a], j + 1 => by show ((0 : Int) : K) = y * ((0 : Int) : K) + x * ((0 : Int) : K); rw [Ring.intCast_zero]; grind
  | a :: b :: l, 0 => by show ((y * a + x * b : Int) : K) = y * (a : K) + x * (b : K); rw [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul]
  | a :: b :: l, j + 1 => take_cast x y (b :: l) j
theorem absorb_times (t : K) : (xs : List K) → (c : Nat → K) → absorb xs (fun j => t * c j) = fun j => t * absorb xs c j
  | [], _ => rfl
  | x :: xs, c => by
      show absorb xs _ = fun j => t * absorb xs (step x c) j
      rw [← absorb_times t xs, show step x (fun j => t * c j) = fun j => t * step x c j by funext j; simp only [step]; grind]
theorem takes_cast {x y : Int} {m : K} (h : y * m = x) : (n : Nat) → (l : List Int) →
    (cast (takes x y n l) : Nat → K) = fun j => (y : K) ^ n * absorb (List.replicate n m) (cast l) j
  | 0, l => by funext j; show cast l j = (y : K) ^ 0 * cast l j; rw [Semiring.pow_zero]; grind
  | n + 1, l => by
      show cast (takes x y n (take x y l)) = fun j => (y : K) ^ (n + 1) * absorb (List.replicate n m) (step m (cast l)) j
      have e : (cast (take x y l) : Nat → K) = fun j => (y : K) * step m (cast l) j := by
        funext j; rw [take_cast]; simp only [step]; grind
      rw [takes_cast h n, e, absorb_times]; funext j; rw [Semiring.pow_succ]; grind

theorem ends_cast (x : Int) (n : Nat) (l : List Int) : (cast (takes x 1 n l) : Nat → K) = absorb (List.replicate n (x : K)) (cast l) := by
  rw [takes_cast (y := 1) (m := (x : K)) (by rw [Ring.intCast_one]; grind)]
  funext j; rw [Ring.intCast_one, Semiring.one_pow]; grind

variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]
theorem every {p : Tree → Prop} : {l : List Tree} → All p l → ∀ t ∈ l, p t
  | _ :: _, h, _, .head _ => h.1
  | _ :: _, h, t, .tail _ m => every h.2 t m
theorem less {a b p : K} (h : 0 < p) (g : 0 ≤ p * b - a * p) : a ≤ b :=
  (Field.IsOrdered.mul_le_mul_iff_of_pos_left h).1 (by grind)
/-- No other values of the unknowns give less. -/
theorem Few.least (F : Few) (hF : F.fits = true) (hs : F.whole.val c = 0)
    (hl : All (fun t => 0 ≤ (Tree.sub t (.num F.low)).val c) F.unknowns)
    (hh : All (fun t => 0 ≤ (Tree.sub (.num F.high) t).val c) F.unknowns) : 0 ≤ F.gap.val c := by
  have ⟨a, b, k, m, hk, hm, sm, tm⟩ := reached (l := (F.low : K)) (h := (F.high : K)) F.unknowns.length (cast F.parts) (F.unknowns.map (·.val c)) (List.length_map ..) fun x hx => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have g : 0 ≤ t.val c - denoteInt F.low := every hl t ht
    have e : 0 ≤ denoteInt F.high - t.val c := every hh t ht
    rw [denoteInt_eq] at g e; constructor <;> grind
  have hs : (sumTree F.unknowns).val c - denoteInt F.sum = 0 := hs
  rw [sum_val, denoteInt_eq, ← sm, sum_append, sum_append, sum_replicate, sum_replicate, sum_replicate] at hs
  have e : ((k : Int) : K) * m = ((F.sum - a * F.low - b * F.high : Int) : K) := by
    rw [Ring.intCast_sub, Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_mul, Ring.intCast_natCast, Ring.intCast_natCast, Ring.intCast_natCast]; grind
  have hF := List.all_eq_true.1 (List.all_eq_true.1 hF a (List.mem_range.2 (by omega))) b (List.mem_range.2 (by omega))
  rw [show F.unknowns.length - a - b = k by omega] at hF
  have q : (0 : K) ≤ ((k : Int) : K) := OrderedRing.nonneg_intCast_of_nonneg _ (Int.natCast_nonneg k)
  have p1 : (k : Int) * F.low ≤ F.sum - a * F.low - b * F.high := OrderedRing.le_of_intCast_le_intCast (R := K) _ _ <| by
    rw [← e, Ring.intCast_mul]
    rcases hm with rfl | hm
    · rw [show (((0 : Nat) : Int) : K) = 0 from Ring.intCast_zero]; grind
    · exact OrderedRing.mul_le_mul_of_nonneg_left hm.1 q
  have p2 : F.sum - a * F.low - b * F.high ≤ (k : Int) * F.high := OrderedRing.le_of_intCast_le_intCast (R := K) _ _ <| by
    rw [← e, Ring.intCast_mul]
    rcases hm with rfl | hm
    · rw [show (((0 : Nat) : Int) : K) = 0 from Ring.intCast_zero]; grind
    · exact OrderedRing.mul_le_mul_of_nonneg_left hm.2 q
  simp only [Few.holds, p1, p2, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hF
  have r := OrderedRing.nonneg_intCast_of_nonneg (R := K) _ (Int.sub_nonneg_of_le hF)
  rw [Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_natCast, Semiring.natCast_pow] at r
  have f := congrFun (takes_cast e k (takes F.high 1 b (takes F.low 1 a F.parts))) 0
  rw [ends_cast, ends_cast, ← absorb_append, ← absorb_append, Ring.intCast_natCast] at f
  have r := back f r
  have p : (0 : K) < (k : K) ^ k := by
    rw [← Semiring.natCast_pow]
    exact OrderedRing.pos_natCast_of_pos _ (by cases k with | zero => decide | succ k => exact Nat.pow_pos (Nat.succ_pos k))
  have g := less p r
  show 0 ≤ (totalTree F.unknowns (F.parts.map .num)).val c - denoteInt F.best
  rw [total_val, denoteInt_eq, show read c (F.parts.map .num) = cast F.parts from funext (read_cast c F.parts)]
  exact Nietslov.Squares.gap (Std.IsPreorder.le_trans _ _ _ g tm)
end
end Nietslov.Levels
