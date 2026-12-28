
/- Changes of coordinates. Rows, the objective and a sum of squares stay the
same along some linear motions. Then the claim may be shown where one unknown
after the other is largest, since all velocities of that unknown are zero
there. No point needs to be the largest one. Small steps come as close as one
likes, and every claim here holds in the limit. -/
namespace Nietslov.Squares
open Lean.Grind Lean.Grind.CommRing

/-- Velocities of some unknowns. The others stay. -/
abbrev Motion := List (Nat × Tree)
def speed (a : Motion) (i : Nat) : Tree := a.foldr (fun x t => cond (Nat.beq i x.1) x.2 t) (.num 0)

/-- The derivative along a motion. -/
def Tree.slope (a : Motion) : Tree → Tree
  | .num _ => .num 0
  | .var i => speed a i
  | .add p q => .add (p.slope a) (q.slope a)
  | .sub p q => .sub (p.slope a) (q.slope a)
  | .mul p q => .add (.mul (p.slope a) q) (.mul p (q.slope a))
  | .over p n => .over (p.slope a) n
  | .pow p k => .mul (.mul (.num k) (.pow p (k - 1))) (p.slope a)

/-- A sum of squares of these unknowns, each more than zero times. -/
def sizes (l : List (Nat × Nat)) : Tree := l.foldr (fun x t => .add (.mul (.num (x.2 + 1 : Nat)) (.pow (.var x.1) 2)) t) (.num 0)

/-- Motions by the unknown that is largest on them. -/
abbrev Moves := List (Nat × List Motion)
def moving (m : Moves) : List Motion := m.flatMap (·.2)
/-- The velocities of these unknowns. -/
def resting (m : Moves) : List Tree := m.flatMap fun p => p.2.map fun a => speed a p.1
/-- Later motions leave the unknowns of earlier ones alone. -/
def Moves.apart : Moves → Bool
  | [] => true
  | p :: m => (moving m).all (fun a => a.all fun x => !Nat.beq p.1 x.1) && Moves.apart m

/-- Whether these rows and the sum of squares stay the same. -/
noncomputable def keeps (B : Nat) (l : List (Nat × Nat)) (m : Moves) (rows : List Tree) : Bool :=
  Moves.apart m && (moving m).all fun a => a.all (fun x => l.any fun y => Nat.beq x.1 y.1) &&
    (sizes l :: rows).all fun t => equal B (t.slope a).whole (.num 0)

/-- An unknown, its value in terms of the others, and the proof as in `check`. -/
abbrev Solved := Nat × Tree × Nat × Nat × List (Nat × List Nat × Terms)
def places (l : List Solved) : List (Nat × Tree) := l.map fun s => (s.1, s.2.1)

/-- Whether equations give these unknowns one after the other. -/
noncomputable def settles (zero : List Tree) (done : List (Nat × Tree)) : List Solved → Bool
  | [] => true
  | (i, x, B, n, m) :: l => check [] (zero.map (·.after done)) (.sub (.var i) x) B n [] m && settles zero (done ++ [(i, x)]) l

section
attribute [local instance] Semiring.natCast Ring.intCast

/-- Every number is at most some whole number. -/
def Archimedean (K : Type) [Lean.Grind.Field K] [LE K] : Prop := ∀ x : K, ∃ n : Nat, x ≤ (n : K)
theorem archimedean_rat : Archimedean Rat := fun x =>
  ⟨x.ceil.toNat, Rat.le_trans Rat.le_ceil (Rat.intCast_le_intCast.mpr (Int.self_le_toNat _))⟩

variable {K : Type} [Lean.Grind.Field K]

theorem speed_zero {a : Motion} {i : Nat} (h : a.all (fun x => !Nat.beq i x.1) = true) (x : Nat → K) : (speed a i).val x = 0 := by
  have : speed a i = .num 0 := by
    induction a with
    | nil => rfl
    | cons p a ih =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
      show cond (Nat.beq i p.1) p.2 (speed a i) = _
      rw [h.1, ih h.2]; rfl
  rw [this]; exact run_zero x

theorem put_val (i : Nat) (x : Tree) (w : Nat → K) : (t : Tree) →
    (Tree.put i x t).val w = t.val fun j => cond (Nat.beq i j) (x.val w) (w j)
  | .num _ => rfl
  | .var j => by show (cond (Nat.beq i j) x (.var j)).val w = cond (Nat.beq i j) (x.val w) (w j); cases Nat.beq i j <;> rfl
  | .add a b => by show (Tree.put i x a).val w + (Tree.put i x b).val w = _; rw [put_val, put_val]; rfl
  | .sub a b => by show (Tree.put i x a).val w - (Tree.put i x b).val w = _; rw [put_val, put_val]; rfl
  | .mul a b => by show (Tree.put i x a).val w * (Tree.put i x b).val w = _; rw [put_val, put_val]; rfl
  | .over a n => by show (Tree.put i x a).val w / OfNat.ofNat (n + 1) = _; rw [put_val]; rfl
  | .pow a k => by show (Tree.put i x a).val w ^ k = _; rw [put_val]; rfl

/-- Replacing unknowns in an expression replaces them in the point. -/
theorem after_val (w : Nat → K) : (l : List (Nat × Tree)) → (t : Tree) → (t.after l).val w = t.val fun j => ((Tree.var j).after l).val w
  | [], _ => rfl
  | p :: l, t => by
      show ((Tree.put p.1 p.2 t).after l).val w = t.val fun j => ((Tree.put p.1 p.2 (.var j)).after l).val w
      rw [after_val w l, put_val]
      congr 1; funext j
      rw [after_val w l (Tree.put p.1 p.2 (.var j)), put_val]; rfl

theorem after_last (t : Tree) (l : List (Nat × Tree)) (p : Nat × Tree) : t.after (l ++ [p]) = Tree.put p.1 p.2 (t.after l) := by
  simp only [Tree.after, List.foldl_append, List.foldl_cons, List.foldl_nil]

variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem within {a b c d : K} (ha : -c ≤ a ∧ a ≤ c) (hb : -d ≤ b ∧ b ≤ d) : -(c * d) ≤ a * b ∧ a * b ≤ c * d := by
  have h1 := OrderedRing.mul_nonneg (a := c - a) (b := d + b) (by grind) (by grind)
  have h2 := OrderedRing.mul_nonneg (a := c + a) (b := d - b) (by grind) (by grind)
  have h3 := OrderedRing.mul_nonneg (a := c - a) (b := d - b) (by grind) (by grind)
  have h4 := OrderedRing.mul_nonneg (a := c + a) (b := d + b) (by grind) (by grind)
  constructor <;> grind

theorem share {e b : K} (he : 0 < e) (hb : 0 ≤ b) : ∃ d : K, 0 < d ∧ b * d ≤ e := by
  have h : (0 : K) < 1 := OrderedRing.zero_lt_one
  have h1 : 0 < (b + 1)⁻¹ := Field.IsOrdered.inv_pos_iff.mpr (by grind)
  have h2 := OrderedRing.mul_pos he h1
  refine ⟨e * (b + 1)⁻¹, h2, ?_⟩
  have h3 : (b + 1) * (b + 1)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have h4 : b * (e * (b + 1)⁻¹) = e - e * (b + 1)⁻¹ := by grind
  grind

/-- Numbers between two bounds. -/
def Tame {ι : Type} (a : ι → K) : Prop := ∃ b : K, ∀ i, -b ≤ a i ∧ a i ≤ b
/-- Numbers that become as small as one likes. -/
def Null (a : Nat → K) : Prop := ∀ e : K, 0 < e → ∃ n, ∀ i, n ≤ i → -e ≤ a i ∧ a i ≤ e
def Near (a b : Nat → K) : Prop := Null (fun i => a i - b i)
/-- Numbers that are not negative once others are added that vanish. -/
def Up (a : Nat → K) : Prop := ∃ b, Tame b ∧ Null b ∧ ∀ i, 0 ≤ a i + b i

namespace Tame
variable {ι : Type} {a b : ι → K}
theorem const (c : K) : Tame (fun _ : ι => c) := by
  by_cases h : 0 ≤ c
  · exact ⟨c, fun _ => by constructor <;> grind⟩
  · exact ⟨-c, fun _ => by constructor <;> grind⟩
theorem add (ha : Tame a) (hb : Tame b) : Tame (fun i => a i + b i) := by
  obtain ⟨c, hc⟩ := ha; obtain ⟨d, hd⟩ := hb
  exact ⟨c + d, fun i => by have := hc i; have := hd i; constructor <;> grind⟩
theorem sub (ha : Tame a) (hb : Tame b) : Tame (fun i => a i - b i) := by
  obtain ⟨c, hc⟩ := ha; obtain ⟨d, hd⟩ := hb
  exact ⟨c + d, fun i => by have := hc i; have := hd i; constructor <;> grind⟩
theorem mul (ha : Tame a) (hb : Tame b) : Tame (fun i => a i * b i) := by
  obtain ⟨c, hc⟩ := ha; obtain ⟨d, hd⟩ := hb
  exact ⟨c * d, fun i => within (hc i) (hd i)⟩
theorem pow (ha : Tame a) : (k : Nat) → Tame (fun i => a i ^ k)
  | 0 => by simpa only [Semiring.pow_zero] using Tame.const (1 : K)
  | k + 1 => by simpa only [Semiring.pow_succ] using (pow ha k).mul ha
end Tame

theorem tame_val {ι : Type} {x : ι → Nat → K} (h : ∀ j, Tame (fun i => x i j)) : (t : Tree) → Tame (fun i => t.val (x i))
  | .num _ => Tame.const _
  | .var j => h j
  | .add p q => (tame_val h p).add (tame_val h q)
  | .sub p q => (tame_val h p).sub (tame_val h q)
  | .mul p q => (tame_val h p).mul (tame_val h q)
  | .over p n => by simpa only [Tree.val, Field.div_eq_mul_inv] using (tame_val h p).mul (Tame.const (OfNat.ofNat (n + 1) : K)⁻¹)
  | .pow p k => (tame_val h p).pow k

theorem tame_run {ι : Type} {x : ι → Nat → K} (h : ∀ j, Tame (fun i => x i j)) : (e : Expr) → Tame (fun i => run (x i) e)
  | .num _ | .natCast _ | .intCast _ => Tame.const _
  | .var j => h j
  | .neg a => by
      have h1 := (Tame.const 0).sub (tame_run h a)
      have h2 : (fun i => (0 : K) - run (x i) a) = fun i => run (x i) (.neg a) := funext fun i => by
        show (0 : K) - run (x i) a = - run (x i) a; grind
      exact h2 ▸ h1
  | .add a b => (tame_run h a).add (tame_run h b)
  | .sub a b => (tame_run h a).sub (tame_run h b)
  | .mul a b => (tame_run h a).mul (tame_run h b)
  | .pow a k => (tame_run h a).pow k

namespace Null
variable {a b : Nat → K}
theorem zero : Null (fun _ => (0 : K)) := fun e he => ⟨0, fun _ _ => by constructor <;> grind⟩
theorem add (ha : Null a) (hb : Null b) : Null (fun i => a i + b i) := fun e he => by
  obtain ⟨d, hd, h⟩ := share he (b := 1 + 1) (by have : (0 : K) < 1 := OrderedRing.zero_lt_one; grind)
  obtain ⟨n, hn⟩ := ha d hd; obtain ⟨m, hm⟩ := hb d hd
  exact ⟨n + m, fun i hi => by have := hn i (by omega); have := hm i (by omega); constructor <;> grind⟩
theorem mul (ha : Tame a) (hb : Null b) : Null (fun i => a i * b i) := fun e he => by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd, h⟩ := share he (b := c) (by have := hc 0; grind)
  obtain ⟨n, hn⟩ := hb d hd
  exact ⟨n, fun i hi => by have := within (hc i) (hn i hi); constructor <;> grind⟩
theorem neg (ha : Null a) : Null (fun i => - a i) := fun e he => by
  obtain ⟨n, hn⟩ := ha e he
  exact ⟨n, fun i hi => by have := hn i hi; constructor <;> grind⟩
theorem eq (h : Null a) (e : ∀ i, a i = b i) : Null b := by
  have : a = b := funext e
  exact this ▸ h
end Null

theorem Near.mul {a b c d : Nat → K} (hb : Tame b) (hc : Tame c) (h : Near a b) (g : Near c d) :
    Near (fun i => a i * c i) (fun i => b i * d i) :=
  ((Null.mul hc h).add (Null.mul hb g)).eq fun i => by grind
theorem Near.pow {a b : Nat → K} (ha : Tame a) (hb : Tame b) (h : Near a b) : (k : Nat) → Near (fun i => a i ^ k) (fun i => b i ^ k)
  | 0 => Null.zero.eq fun i => by grind
  | k + 1 => (Near.mul (hb.pow k) ha (Near.pow ha hb h k) h).eq fun i => by grind

theorem near_val {x y : Nat → Nat → K} (hx : ∀ j, Tame (fun i => x i j)) (hy : ∀ j, Tame (fun i => y i j))
    (h : ∀ j, Near (fun i => x i j) (fun i => y i j)) : (t : Tree) → Near (fun i => t.val (x i)) (fun i => t.val (y i))
  | .num _ => Null.zero.eq fun i => by grind [Tree.val]
  | .var j => h j
  | .add p q => ((near_val hx hy h p).add (near_val hx hy h q)).eq fun i => by grind [Tree.val]
  | .sub p q => ((near_val hx hy h p).add (near_val hx hy h q).neg).eq fun i => by grind [Tree.val]
  | .mul p q => Near.mul (tame_val hy p) (tame_val hx q) (near_val hx hy h p) (near_val hx hy h q)
  | .over p n => (Null.mul (Tame.const (OfNat.ofNat (n + 1) : K)⁻¹) (near_val hx hy h p)).eq fun i => by
      simp only [Tree.val, Field.div_eq_mul_inv]; grind
  | .pow p k => Near.pow (tame_val hx p) (tame_val hy p) (near_val hx hy h p) k

namespace Up
variable {a b : Nat → K}
theorem of (h : ∀ i, 0 ≤ a i) : Up a := ⟨_, Tame.const 0, Null.zero, fun i => by have := h i; grind⟩
theorem add (ha : Up a) (hb : Up b) : Up (fun i => a i + b i) := by
  obtain ⟨c, tc, hc, h⟩ := ha; obtain ⟨d, td, hd, g⟩ := hb
  exact ⟨_, tc.add td, hc.add hd, fun i => by have := h i; have := g i; grind⟩
theorem mul (ta : Tame a) (tb : Tame b) (ha : Up a) (hb : Up b) : Up (fun i => a i * b i) := by
  obtain ⟨c, tc, hc, h⟩ := ha; obtain ⟨d, td, hd, g⟩ := hb
  exact ⟨_, ((ta.mul td).add (tb.mul tc)).add (td.mul tc), ((Null.mul ta hd).add (Null.mul tb hc)).add (Null.mul td hc), fun i => by
    have := OrderedRing.mul_nonneg (h i) (g i); grind⟩
theorem near (ta : Tame a) (tb : Tame b) (h : Near a b) (ha : Up a) : Up b := by
  obtain ⟨c, tc, hc, g⟩ := ha
  exact ⟨_, tc.add (ta.sub tb), hc.add h, fun i => by have := g i; grind⟩
theorem limit {b : K} (h : Null fun i => a i - b) (ha : Up a) : 0 ≤ b := by
  obtain ⟨c, _, hc, g⟩ := ha
  by_cases hb : 0 ≤ b
  · exact hb
  · obtain ⟨d, hd, e⟩ := share (e := -b) (b := 1 + 1 + 1) (by grind) (by have : (0 : K) < 1 := OrderedRing.zero_lt_one; grind)
    obtain ⟨n, hn⟩ := h d hd; obtain ⟨k, hk⟩ := hc d hd
    have := hn (n + k) (by omega); have := hk (n + k) (by omega); have := g (n + k)
    grind
end Up

/-- A step along a motion. -/
noncomputable def step (a : Motion) (u : K) (x : Nat → K) (j : Nat) : K := x j + u * (speed a j).val x

theorem taylor_pow {ι : Type} {a b c r u : ι → K} (ha : Tame a) (hb : Tame b) (hr : Tame r) (hu : Tame u)
    (e : ∀ i, c i = a i + u i * b i + u i * u i * r i) : (k : Nat) →
    ∃ s : ι → K, Tame s ∧ ∀ i, c i ^ k = a i ^ k + u i * ((k : K) * a i ^ (k - 1) * b i) + u i * u i * s i
  | 0 => ⟨_, Tame.const 0, fun i => by rw [Semiring.natCast_zero]; grind⟩
  | k + 1 => by
      obtain ⟨s, hs, f⟩ := taylor_pow ha hb hr hu e k
      have hp := ha.pow k; have hq := ((Tame.const (k : K)).mul (ha.pow (k - 1))).mul hb
      refine ⟨_, ((hq.mul hb).add ((hp.mul hr).add (hs.mul ha))).add ((hu.mul ((hq.mul hr).add (hs.mul hb))).add ((hu.mul hu).mul (hs.mul hr))), fun i => ?_⟩
      have h1 : (k : K) * a i ^ (k - 1) * a i = (k : K) * a i ^ k := by
        cases k with
        | zero => rw [Semiring.natCast_zero]; grind
        | succ n => rw [Semiring.pow_succ, Nat.add_sub_cancel, Semiring.mul_assoc]
      have := e i; have := f i
      rw [Semiring.pow_succ, Semiring.natCast_succ, Nat.add_sub_cancel, Semiring.pow_succ]; grind

/-- An expression changes with its derivative, up to a multiple of the square of the step. -/
theorem taylor {ι : Type} {x : ι → Nat → K} {u : ι → K} (h : ∀ j, Tame (fun i => x i j)) (hu : Tame u) (a : Motion) : (t : Tree) →
    ∃ r : ι → K, Tame r ∧ ∀ i, t.val (step a (u i) (x i)) = t.val (x i) + u i * (t.slope a).val (x i) + u i * u i * r i
  | .num n => ⟨_, Tame.const 0, fun i => by
      have : (Tree.num 0).val (x i) = 0 := run_zero (x i)
      show (Tree.num n).val (x i) = _
      rw [Tree.slope, this]; grind⟩
  | .var j => ⟨_, Tame.const 0, fun i => by simp only [Tree.val, Tree.slope, step]; grind⟩
  | .add p q => by
      obtain ⟨r, hr, e⟩ := taylor h hu a p; obtain ⟨s, hs, f⟩ := taylor h hu a q
      exact ⟨_, hr.add hs, fun i => by have := e i; have := f i; simp only [Tree.val, Tree.slope]; grind⟩
  | .sub p q => by
      obtain ⟨r, hr, e⟩ := taylor h hu a p; obtain ⟨s, hs, f⟩ := taylor h hu a q
      exact ⟨_, hr.sub hs, fun i => by have := e i; have := f i; simp only [Tree.val, Tree.slope]; grind⟩
  | .mul p q => by
      obtain ⟨r, hr, e⟩ := taylor h hu a p; obtain ⟨s, hs, f⟩ := taylor h hu a q
      have hp := tame_val h p; have hq := tame_val h q
      have hp' := tame_val h (p.slope a); have hq' := tame_val h (q.slope a)
      refine ⟨_, ((hp'.mul hq').add ((hp.mul hs).add (hr.mul hq))).add ((hu.mul ((hp'.mul hs).add (hr.mul hq'))).add ((hu.mul hu).mul (hr.mul hs))), fun i => ?_⟩
      have := e i; have := f i; simp only [Tree.val, Tree.slope]; grind
  | .over p n => by
      obtain ⟨r, hr, e⟩ := taylor h hu a p
      refine ⟨_, hr.mul (Tame.const (OfNat.ofNat (n + 1) : K)⁻¹), fun i => ?_⟩
      have := e i; simp only [Tree.val, Tree.slope, Field.div_eq_mul_inv]; grind
  | .pow p k => by
      obtain ⟨r, hr, e⟩ := taylor h hu a p
      obtain ⟨s, hs, f⟩ := taylor_pow (tame_val h p) (tame_val h (p.slope a)) hr hu e k
      refine ⟨s, hs, fun i => ?_⟩
      have h1 : (Tree.num k).val (x i) = (k : K) := number (x i) k
      have := f i; simp only [Tree.val, Tree.slope] at *; rw [h1]; exact this

theorem sizes_nonneg (x : Nat → K) : (l : List (Nat × Nat)) → 0 ≤ (sizes l).val x
  | [] => number_nonneg x 0
  | p :: l => by
      have h1 := OrderedRing.mul_nonneg (number_nonneg x (p.2 + 1)) (OrderedRing.sq_nonneg (a := x p.1))
      have h2 := sizes_nonneg x l
      show 0 ≤ run x (Expr.num (p.2 + 1 : Nat)) * x p.1 ^ 2 + (sizes l).val x
      grind

theorem sizes_above (x : Nat → K) (j : Nat) : (l : List (Nat × Nat)) → j ∈ l.map (·.1) → x j ^ 2 ≤ (sizes l).val x
  | p :: l, h => by
      have h1 := OrderedRing.sq_nonneg (a := x p.1)
      have h2 := sizes_nonneg x l
      have h3 := OrderedRing.mul_nonneg (number_nonneg x p.2) h1
      have h4 : run x (Expr.num (p.2 + 1 : Nat)) = run x (Expr.num p.2) + 1 := by rw [number, number, Semiring.natCast_succ]
      have e : (sizes (p :: l)).val x = run x (Expr.num (p.2 + 1 : Nat)) * x p.1 ^ 2 + (sizes l).val x := rfl
      rw [e, h4]
      rcases List.mem_cons.mp h with h | h
      · rw [h]; grind
      · have := sizes_above x j l h; grind

/-- The other unknowns are the same, and the sum of squares is at most one larger. -/
def Held (l : List (Nat × Nat)) (x y : Nat → K) : Prop :=
  (∀ j, j ∉ l.map (·.1) → y j = x j) ∧ (sizes l).val y ≤ (sizes l).val x + 1

theorem held_tame {ι : Type} {l : List (Nat × Nat)} {x : Nat → K} {y : ι → Nat → K} (h : ∀ i, Held l x (y i)) (j : Nat) :
    Tame (fun i => y i j) := by
  by_cases hj : j ∈ l.map (·.1)
  · refine ⟨(sizes l).val x + 2, fun i => ?_⟩
    have h1 := sizes_above (y i) j l hj
    have h2 := (h i).2
    have h3 := sizes_nonneg x l
    have h4 := OrderedRing.sq_nonneg (a := y i j - 1)
    have h5 := OrderedRing.sq_nonneg (a := y i j + 1)
    have h6 : (0 : K) < 1 := OrderedRing.zero_lt_one
    constructor <;> grind
  · have : (fun i => y i j) = fun _ => x j := funext fun i => (h i).1 j hj
    rw [this]; exact Tame.const _

/-- One bound for all of a list. -/
theorem common_bound {α : Type} {p : α → K → Prop} (mono : ∀ a c d, c ≤ d → p a c → p a d) :
    (l : List α) → (∀ a, a ∈ l → ∃ c, p a c) → ∃ c, 0 ≤ c ∧ ∀ a, a ∈ l → p a c
  | [], _ => ⟨0, Std.le_refl _, fun _ h => absurd h (List.not_mem_nil)⟩
  | a :: l, h => by
      obtain ⟨c, hc⟩ := h a (List.mem_cons_self ..)
      obtain ⟨d, hd, g⟩ := common_bound mono l fun b hb => h b (List.mem_cons_of_mem _ hb)
      have hm : ∃ m : K, c ≤ m ∧ d ≤ m := by
        by_cases e : c ≤ d
        · exact ⟨d, e, Std.le_refl _⟩
        · exact ⟨c, Std.le_refl _, by grind⟩
      obtain ⟨m, h1, h2⟩ := hm
      refine ⟨m, by grind, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with e | e
      · exact e ▸ mono _ _ _ h1 hc
      · exact mono _ _ _ h2 (g b e)

/-- A sum of multiples of unknowns, and its velocity. -/
noncomputable def height (f : List (K × Nat)) (x : Nat → K) : K := f.foldr (fun p s => p.1 * x p.2 + s) 0
noncomputable def gain (f : List (K × Nat)) (a : Motion) (x : Nat → K) : K := height f fun j => (speed a j).val x

theorem height_step (a : Motion) (u : K) (x : Nat → K) : (f : List (K × Nat)) → height f (step a u x) = height f x + u * gain f a x
  | [] => by show (0 : K) = 0 + u * 0; grind
  | p :: f => by
      have := height_step a u x f
      show p.1 * (x p.2 + u * (speed a p.2).val x) + height f (step a u x) = p.1 * x p.2 + height f x + u * (p.1 * (speed a p.2).val x + gain f a x)
      grind

theorem gain_scaled (c : K) (a : Motion) (x : Nat → K) : (f : List (K × Nat)) →
    gain (f.map fun p => (c * p.1, p.2)) a x = c * gain f a x
  | [] => by show (0 : K) = c * 0; grind
  | p :: f => by
      have := gain_scaled c a x f
      show c * p.1 * (speed a p.2).val x + gain (f.map fun p => (c * p.1, p.2)) a x = c * (p.1 * (speed a p.2).val x + gain f a x)
      grind

theorem height_tame {ι : Type} {y : ι → Nat → K} (h : ∀ j, Tame (fun i => y i j)) : (f : List (K × Nat)) → Tame (fun i => height f (y i))
  | [] => Tame.const 0
  | p :: f => ((Tame.const p.1).mul (h p.2)).add (height_tame h f)

def Small (a e : K) : Prop := -e ≤ a ∧ a ≤ e
theorem Small.mono {a e d : K} (h : e ≤ d) (g : Small a e) : Small a d := ⟨by have := g.1; grind, by have := g.2; grind⟩

/-- Many small steps along the motions end where none of them gains much. -/
theorem climb (archimedean : Archimedean K) (l : List (Nat × Nat)) (keep : List Tree) (all : List Motion)
    (same : ∀ t, t ∈ sizes l :: keep → ∀ a, a ∈ all → ∀ x : Nat → K, (t.slope a).val x = 0)
    (still : ∀ a, a ∈ all → ∀ j, j ∉ l.map (·.1) → ∀ x : Nat → K, (speed a j).val x = 0)
    (x : Nat → K) (f : List (K × Nat)) {e d : K} (he : 0 < e) (hd : 0 < d) :
    ∃ y, Held l x y ∧ (∀ t, t ∈ keep → Small (t.val y - t.val x) e) ∧ ∀ a, a ∈ all → Small (gain f a y) d := by
  have one : (0 : K) < 1 := OrderedRing.zero_lt_one
  let ι := { p : (Nat → K) × K // Held l x p.1 ∧ Small p.2 1 }
  have hy (j : Nat) : Tame (fun i : ι => i.1.1 j) := held_tame (fun i : ι => i.2.1) j
  have hu : Tame (fun i : ι => i.1.2) := ⟨1, fun i => i.2.2⟩
  -- One constant for all rows and motions.
  have h1 : ∃ c : K, 0 ≤ c ∧ ∀ t, t ∈ sizes l :: keep → ∀ a, a ∈ all → ∀ i : ι,
      Small (t.val (step a i.1.2 i.1.1) - t.val i.1.1) (i.1.2 * i.1.2 * c) := by
    have more (u : ι) {c d : K} (h : c ≤ d) : u.1.2 * u.1.2 * c ≤ u.1.2 * u.1.2 * d := by
      have h1 := OrderedRing.sq_nonneg (a := u.1.2)
      have h2 := OrderedRing.mul_nonneg h1 (b := d - c) (by grind)
      grind
    refine common_bound (p := fun (t : Tree) c => ∀ a, a ∈ all → ∀ i : ι, Small (t.val (step a i.1.2 i.1.1) - t.val i.1.1) (i.1.2 * i.1.2 * c))
      (fun t c d h g a ha i => (g a ha i).mono (more i h)) _ fun t ht => ?_
    have h2 := common_bound (p := fun a c => ∀ i : ι, Small (t.val (step a i.1.2 i.1.1) - t.val i.1.1) (i.1.2 * i.1.2 * c))
      (fun a c d h g i => (g i).mono (more i h)) all fun a ha => by
        obtain ⟨r, ⟨c, hc⟩, h⟩ := taylor hy hu a t
        refine ⟨c, fun i => ?_⟩
        have h1 := h i
        rw [same t ht a ha] at h1
        have h2 := within (a := i.1.2 * i.1.2) (c := i.1.2 * i.1.2) (by have := OrderedRing.sq_nonneg (a := i.1.2); constructor <;> grind) (hc i)
        constructor <;> grind [Small]
    obtain ⟨c, _, h⟩ := h2
    exact ⟨c, h⟩
  obtain ⟨c, hc, h1⟩ := h1
  obtain ⟨b, hb⟩ := height_tame hy f
  by_cases found : ∃ y, Held l x y ∧ (∀ t, t ∈ keep → Small (t.val y - t.val x) e) ∧ ∀ a, a ∈ all → Small (gain f a y) d
  · exact found
  -- Every step gains s d, so n of them end above the bound.
  obtain ⟨g, hg, g1, g2⟩ : ∃ g : K, 0 < g ∧ g ≤ e ∧ g ≤ 1 := by
    by_cases h : e ≤ 1
    · exact ⟨e, he, Std.le_refl _, h⟩
    · exact ⟨1, one, by grind, Std.le_refl _⟩
  have hb0 : 0 ≤ b := by have := hb ⟨(x, 0), ⟨fun _ _ => rfl, by grind⟩, by constructor <;> grind⟩; grind
  have inv {a : K} (h : 0 < a) : 0 < a⁻¹ := Field.IsOrdered.inv_pos_iff.mpr h
  obtain ⟨m, hm0, hm⟩ : ∃ m : K, 0 < m ∧ m * d = 2 * b + 1 :=
    ⟨(2 * b + 1) * d⁻¹, OrderedRing.mul_pos (by grind) (inv hd), by have := Field.mul_inv_cancel (a := d) (by grind); grind⟩
  obtain ⟨q, hq0, hq⟩ : ∃ q : K, 0 ≤ q ∧ q * g = c * (m * m) :=
    ⟨c * (m * m) * g⁻¹, OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hc (Std.le_of_lt (OrderedRing.mul_pos hm0 hm0))) (Std.le_of_lt (inv hg)),
      by have := Field.mul_inv_cancel (a := g) (by grind); grind⟩
  obtain ⟨n, hn⟩ := archimedean (m + q)
  have hn0 : (0 : K) < (n : K) := by grind
  obtain ⟨s, hs, hs1⟩ : ∃ s : K, 0 < s ∧ (n : K) * s = m :=
    ⟨m * (n : K)⁻¹, OrderedRing.mul_pos hm0 (inv hn0), by have := Field.mul_inv_cancel (a := (n : K)) (by grind); grind⟩
  have cancel {a : K} (h : 0 ≤ (n : K) * a) : 0 ≤ a := by
    by_cases h1 : 0 ≤ a
    · exact h1
    · have := OrderedRing.mul_pos hn0 (b := -a) (by grind); grind
  have hs2 : s ≤ 1 := by have := cancel (a := 1 - s) (by grind); grind
  have hs3 : (n : K) * (s * s * c) ≤ g := by
    have h2 := OrderedRing.mul_nonneg (a := (n : K) - q) (b := g) (by grind) (by grind)
    have := cancel (a := g - (n : K) * (s * s * c)) (by grind)
    grind
  have hs4 : 0 ≤ s * s * c := OrderedRing.mul_nonneg (Std.le_of_lt (OrderedRing.mul_pos hs hs)) hc
  have less {k : Nat} (h : k ≤ n) : (k : K) * (s * s * c) ≤ g := by
    have h2 := OrderedRing.natCast_le_natCast_of_le (R := K) k n h
    have := OrderedRing.mul_nonneg (a := (n : K) - (k : K)) (by grind) hs4
    grind
  have walk (k : Nat) : k ≤ n → ∃ y, Held l x y ∧ (∀ t, t ∈ sizes l :: keep → Small (t.val y - t.val x) ((k : K) * (s * s * c))) ∧
      height f x + (k : K) * (s * d) ≤ height f y := by
    induction k with
    | zero => exact fun _ => ⟨x, ⟨fun _ _ => rfl, by grind⟩, fun t _ => by rw [Semiring.natCast_zero]; constructor <;> grind, by rw [Semiring.natCast_zero]; grind⟩
    | succ k ih =>
      intro hk
      obtain ⟨y, h2, h3, h4⟩ := ih (by omega)
      have ⟨a, ha, h5⟩ : ∃ a, a ∈ all ∧ ¬ Small (gain f a y) d := by
        refine Classical.byContradiction fun h => found ⟨y, h2, fun t ht => (h3 t (List.mem_cons_of_mem _ ht)).mono (Std.le_trans (less (by omega)) g1), fun a ha => ?_⟩
        exact Classical.byContradiction fun g => h ⟨a, ha, g⟩
      have ⟨u, hu1, hu2, hu3⟩ : ∃ u : K, Small u 1 ∧ u * u = s * s ∧ s * d ≤ u * gain f a y := by
        by_cases h6 : d < gain f a y
        · refine ⟨s, ⟨by grind, hs2⟩, rfl, ?_⟩
          have := OrderedRing.mul_pos hs (b := gain f a y - d) (by grind); grind
        · refine ⟨-s, ⟨by grind, by grind⟩, by grind, ?_⟩
          have h7 : gain f a y < -d := by
            by_cases h8 : gain f a y < -d
            · exact h8
            · exact absurd ⟨by grind, by grind⟩ h5
          have := OrderedRing.mul_pos hs (b := - gain f a y - d) (by grind); grind
      have h6 := fun t ht => h1 t ht a ha ⟨(y, u), h2, hu1⟩
      simp only [hu2] at h6
      have h7 : ∀ t, t ∈ sizes l :: keep → Small (t.val (step a u y) - t.val x) (((k + 1 : Nat) : K) * (s * s * c)) := fun t ht => by
        have := h6 t ht; have := h3 t ht
        rw [Semiring.natCast_succ]; constructor <;> grind [Small]
      refine ⟨step a u y, ⟨fun j hj => ?_, ?_⟩, h7, ?_⟩
      · show y j + u * (speed a j).val y = x j
        rw [still a ha j hj, h2.1 j hj]; grind
      · have := (h7 _ (List.mem_cons_self ..)).2; have := less hk; grind
      · rw [height_step, Semiring.natCast_succ]; grind
  obtain ⟨y, h2, _, h4⟩ := walk n (Nat.le_refl _)
  have h5 : height f y ≤ b := (hb ⟨(y, 0), h2, by constructor <;> grind⟩).2
  have h6 : -b ≤ height f x := (hb ⟨(x, 0), ⟨fun _ _ => rfl, by grind⟩, by constructor <;> grind⟩).1
  have h7 : (n : K) * (s * d) = 2 * b + 1 := by rw [← Semiring.mul_assoc, hs1, hm]
  grind

/-- A sum that gains little only where all velocities are small. Each unknown weighs much more than the later ones. -/
theorem levels (l : List (Nat × Nat)) (x : Nat → K) {g : K} (hg : 0 < g) : (m : Moves) → m.apart = true →
    ∃ (f : List (K × Nat)) (d : K), 0 < d ∧ ∀ y, Held l x y → (∀ a, a ∈ moving m → Small (gain f a y) d) →
      ∀ t, t ∈ resting m → Small (t.val y) g
  | [], _ => ⟨[], 1, OrderedRing.zero_lt_one, fun _ _ _ _ h => absurd h (List.not_mem_nil)⟩
  | p :: m, h => by
      simp only [Moves.apart, Bool.and_eq_true] at h
      obtain ⟨f, d, hd, ih⟩ := levels l x hg m h.2
      have one : (0 : K) < 1 := OrderedRing.zero_lt_one
      let ι := { y : Nat → K // Held l x y }
      have hy (j : Nat) : Tame (fun i : ι => i.1 j) := held_tame (fun i : ι => i.2) j
      obtain ⟨b, hb, h1⟩ := common_bound (p := fun a c => ∀ i : ι, Small (gain f a i.1) c) (fun a c d h g i => (g i).mono h) p.2 fun a _ => by
        obtain ⟨c, hc⟩ := height_tame (y := fun (i : ι) j => (speed a j).val i.1) (fun j => tame_val hy _) f
        exact ⟨c, hc⟩
      obtain ⟨e, he, h2⟩ := share hg (b := 1 + 1) (by grind)
      obtain ⟨c, hc, h3⟩ := share he hb
      have h4 : ∃ s : K, 0 < s ∧ s ≤ e ∧ s ≤ c * d := by
        have := OrderedRing.mul_pos hc hd
        by_cases h : e ≤ c * d
        · exact ⟨e, he, Std.le_refl _, h⟩
        · exact ⟨c * d, this, by grind, Std.le_refl _⟩
      obtain ⟨s, hs, s1, s2⟩ := h4
      refine ⟨(1, p.1) :: f.map fun q => (c * q.1, q.2), s, hs, fun y held small t ht => ?_⟩
      have total (a : Motion) : gain ((1, p.1) :: f.map fun q => (c * q.1, q.2)) a y = (speed a p.1).val y + c * gain f a y := by
        show 1 * (speed a p.1).val y + gain (f.map fun q => (c * q.1, q.2)) a y = _; rw [gain_scaled]; grind
      have split : t ∈ p.2.map (fun a => speed a p.1) ∨ t ∈ resting m := by simpa [resting] using ht
      rcases split with ht | ht
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
        have h5 := small a (by simp only [moving, List.flatMap_cons, List.mem_append]; exact .inl ha)
        rw [total] at h5
        have h6 := within (a := c) (c := c) (by constructor <;> grind) (h1 a ha ⟨y, held⟩)
        constructor <;> grind [Small]
      · refine ih y held (fun a ha => ?_) t ht
        have h5 := small a (by simp only [moving, List.flatMap_cons, List.mem_append]; exact .inr ha)
        rw [total, speed_zero (List.all_eq_true.mp h.1 a ha)] at h5
        constructor
        · by_cases h7 : -d ≤ gain f a y
          · exact h7
          · have := OrderedRing.mul_pos hc (b := - d - gain f a y) (by grind); grind [Small]
        · by_cases h7 : gain f a y ≤ d
          · exact h7
          · have := OrderedRing.mul_pos hc (b := gain f a y - d) (by grind); grind [Small]

/-- Points where all velocities vanish in the end, and the rows keep their values. -/
theorem orbit (archimedean : Archimedean K) (l : List (Nat × Nat)) (keep : List Tree) (m : Moves)
    (same : ∀ t, t ∈ sizes l :: keep → ∀ a, a ∈ moving m → ∀ x : Nat → K, (t.slope a).val x = 0)
    (still : ∀ a, a ∈ moving m → ∀ j, j ∉ l.map (·.1) → ∀ x : Nat → K, (speed a j).val x = 0)
    (h : m.apart = true) (x : Nat → K) :
    ∃ y : Nat → Nat → K, (∀ j, Tame (fun i => y i j)) ∧ (∀ t, t ∈ keep → Null (fun i => t.val (y i) - t.val x)) ∧
      ∀ t, t ∈ resting m → Null (fun i => t.val (y i)) := by
  have hp (i : Nat) : (0 : K) < ((i + 1 : Nat) : K)⁻¹ :=
    Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.pos_natCast_of_pos (i + 1) (Nat.succ_pos i))
  have each (i : Nat) : ∃ y, Held l x y ∧ (∀ t, t ∈ keep → Small (t.val y - t.val x) ((i + 1 : Nat) : K)⁻¹) ∧
      ∀ t, t ∈ resting m → Small (t.val y) ((i + 1 : Nat) : K)⁻¹ := by
    obtain ⟨f, d, hd, h1⟩ := levels l x (hp i) m h
    obtain ⟨y, h2, h3, h4⟩ := climb archimedean l keep (moving m) same still x f (hp i) hd
    exact ⟨y, h2, h3, h1 y h2 h4⟩
  have small (e : K) (he : 0 < e) : ∃ n : Nat, ∀ i, n ≤ i → ((i + 1 : Nat) : K)⁻¹ ≤ e := by
    obtain ⟨n, hn⟩ := archimedean e⁻¹
    refine ⟨n, fun i hi => ?_⟩
    have h1 := OrderedRing.natCast_le_natCast_of_le (R := K) n i hi
    have h2 : ((i + 1 : Nat) : K) = (i : K) + 1 := Semiring.natCast_succ i
    have h3 : ((i + 1 : Nat) : K) * ((i + 1 : Nat) : K)⁻¹ = 1 := Field.mul_inv_cancel (by
      have := OrderedRing.pos_natCast_of_pos (R := K) (i + 1) (Nat.succ_pos i); grind)
    have h4 : e * e⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    generalize e⁻¹ = v at hn h4
    have h5 := OrderedRing.mul_nonneg (Std.le_of_lt he) (b := ((i + 1 : Nat) : K) - v) (by grind)
    have h6 := OrderedRing.mul_nonneg h5 (Std.le_of_lt (hp i))
    have h7 : e * (((i + 1 : Nat) : K) - v) * ((i + 1 : Nat) : K)⁻¹ = e - ((i + 1 : Nat) : K)⁻¹ := by
      generalize ((i + 1 : Nat) : K)⁻¹ = w at h3 ⊢
      generalize ((i + 1 : Nat) : K) = z at h3 ⊢
      grind
    grind
  refine ⟨fun i => Classical.choose (each i), held_tame fun i => (Classical.choose_spec (each i)).1, fun t ht e he => ?_, fun t ht e he => ?_⟩
  · obtain ⟨n, hn⟩ := small e he
    exact ⟨n, fun i hi => ((Classical.choose_spec (each i)).2.1 t ht).mono (hn i hi)⟩
  · obtain ⟨n, hn⟩ := small e he
    exact ⟨n, fun i hi => ((Classical.choose_spec (each i)).2.2 t ht).mono (hn i hi)⟩

theorem null_zeros {x : Nat → Nat → K} (h : ∀ j, Tame (fun i => x i j)) (r : List Expr) (g : All (fun e => Null fun i => run (x i) e) r) :
    (l : List (Nat × List Nat × Terms)) → Null fun i => run (x i) (zeros r l)
  | [] => Null.zero.eq fun i => (run_zero (x i)).symm
  | t :: l => by
      have h1 := All.get (p := fun e => Null fun i => run (x i) e) (Null.zero.eq fun i => (run_zero (x i)).symm) r g t.1
      exact ((Null.mul ((tame_run h (poly t.2.2)).mul (tame_run h (product r t.2.1))) h1).add (null_zeros h r g l)).eq fun i => rfl

theorem up_product {x : Nat → Nat → K} (h : ∀ j, Tame (fun i => x i j)) (r : List Expr) (g : All (fun e => Up fun i => run (x i) e) r) :
    (l : List Nat) → Up fun i => run (x i) (product r l)
  | [] => Up.of fun i => number_nonneg (x i) 1
  | j :: l => Up.mul (tame_run h _) (tame_run h _)
      (All.get (p := fun e => Up fun i => run (x i) e) (Up.of fun i => number_nonneg (x i) 0) r g j) (up_product h r g l)

theorem up_squares {x : Nat → Nat → K} (h : ∀ j, Tame (fun i => x i j)) (r : List Expr) (g : All (fun e => Up fun i => run (x i) e) r) :
    (l : List (Nat × List Nat × Terms)) → Up fun i => run (x i) (squares r l)
  | [] => Up.of fun i => number_nonneg (x i) 0
  | t :: l => by
      have h1 : Up fun i => run (x i) (Expr.mul (.num t.1) (.pow (poly t.2.2) 2)) :=
        Up.of fun i => OrderedRing.mul_nonneg (number_nonneg (x i) t.1) (OrderedRing.sq_nonneg (a := run (x i) (poly t.2.2)))
      exact (Up.mul (tame_run h _) (tame_run h _) h1 (up_product h r g t.2.1)).add (up_squares h r g l)

variable [IsCharP K 0]

theorem equal_zero {B : Nat} {t : Tree} (h : equal B t.whole (.num 0) = true) (x : Nat → K) : t.val x = 0 := by
  have h1 := equal_eq x h
  rw [t.clear x, run_zero] at h1
  rcases Field.of_mul_eq_zero h1 with e | e
  · have := OrderedRing.pos_natCast_of_pos (R := K) t.by t.by_pos; grind
  · exact e

theorem unit_factor (n : Nat) (d : Tree) : ∃ w : K, w * ((n + 1 : Nat) : K) * (d.by : K) = 1 ∧ 0 ≤ w := by
  have h := OrderedRing.mul_pos (OrderedRing.pos_natCast_of_pos (R := K) (n + 1) (Nat.succ_pos n)) (OrderedRing.pos_natCast_of_pos (R := K) d.by d.by_pos)
  refine ⟨(((n + 1 : Nat) : K) * (d.by : K))⁻¹, ?_, Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr h)⟩
  have := Field.mul_inv_cancel (a := ((n + 1 : Nat) : K) * (d.by : K)) (by grind)
  grind

/-- An identity as in `check`, for rows that hold in the end. -/
theorem up_check {x : Nat → Nat → K} (h : ∀ j, Tame (fun i => x i j)) {least zero : List Tree} {d : Tree} {B n : Nat}
    {s m : List (Nat × List Nat × Terms)} (c : check least zero d B n s m = true)
    (hl : All (fun t => Up fun i => t.val (x i)) least) (hz : All (fun t => Null fun i => t.val (x i)) zero) :
    Up (fun i => d.val (x i)) ∧ (s = [] → Null fun i => d.val (x i)) := by
  have h1 (i : Nat) : run (x i) (Expr.num (n + 1 : Nat)) * run (x i) d.whole
    = run (x i) (squares (least.map Tree.whole) s) + run (x i) (zeros (zero.map Tree.whole) m) := equal_eq (x i) c
  have h2 := null_zeros h (zero.map Tree.whole) (All.map (p := fun t => Null fun i => t.val (x i)) (q := fun e => Null fun i => run (x i) e)
    (fun t ht => (Null.mul (Tame.const (t.by : K)) ht).eq fun i => (t.clear (x i)).symm) zero hz) m
  have h3 := up_squares h (least.map Tree.whole) (All.map (p := fun t => Up fun i => t.val (x i)) (q := fun e => Up fun i => run (x i) e)
    (fun t ht => by
      have h4 := Up.mul (Tame.const (t.by : K)) (tame_val h t) (Up.of fun _ => OrderedRing.natCast_nonneg) ht
      have h5 : (fun i => (t.by : K) * t.val (x i)) = fun i => run (x i) t.whole := funext fun i => (t.clear (x i)).symm
      exact h5 ▸ h4) least hl) s
  obtain ⟨w, hw, w0⟩ := unit_factor (K := K) n d
  have h6 (i : Nat) : d.val (x i) = w * (run (x i) (squares (least.map Tree.whole) s) + run (x i) (zeros (zero.map Tree.whole) m)) := by
    rw [← h1 i, number, d.clear (x i)]; grind
  constructor
  · have h4 := tame_run h (zeros (zero.map Tree.whole) m)
    have h7 : Up fun i => run (x i) (zeros (zero.map Tree.whole) m) :=
      ⟨_, (Tame.const 0).sub h4, h2.neg.eq fun i => by grind, fun i => by grind⟩
    have h8 := Up.mul (Tame.const w) ((tame_run h _).add (tame_run h _)) (Up.of fun _ => w0) (h3.add h7)
    have h9 : (fun i => w * (run (x i) (squares (least.map Tree.whole) s) + run (x i) (zeros (zero.map Tree.whole) m))) = fun i => d.val (x i) :=
      funext fun i => (h6 i).symm
    exact h9 ▸ h8
  · intro e
    refine (Null.mul (Tame.const w) h2).eq fun i => ?_
    rw [h6 i, e]
    have : run (x i) (squares (least.map Tree.whole) []) = 0 := run_zero (x i)
    rw [this]; grind

/-- What the equations give can be put in for the unknowns. -/
theorem settle {y : Nat → Nat → K} (h : ∀ j, Tame (fun i => y i j)) (zero : List Tree)
    (hz : ∀ t, t ∈ zero → Null fun i => t.val (y i)) : (l : List Solved) → (done : List (Nat × Tree)) → settles zero done l = true →
    (∀ j, Near (fun i => ((Tree.var j).after done).val (y i)) fun i => y i j) →
    ∀ j, Near (fun i => ((Tree.var j).after (done ++ places l)).val (y i)) fun i => y i j
  | [], done, _, near => by simpa [places] using near
  | (k, x, B, n, m) :: l, done, c, near => by
      simp only [settles, Bool.and_eq_true] at c
      have ht (j : Nat) : Tame (fun i => ((Tree.var j).after done).val (y i)) := tame_val h _
      have rows : All (fun t => Null fun i => t.val (y i)) (zero.map (·.after done)) := by
        clear c
        induction zero with
        | nil => trivial
        | cons t zero ih =>
          refine ⟨?_, ih fun t ht => hz t (List.mem_cons_of_mem _ ht)⟩
          have h1 := near_val (x := fun i j => ((Tree.var j).after done).val (y i)) ht h near t
          have h2 := hz t (List.mem_cons_self ..)
          exact (Null.add h1 h2).eq fun i => by rw [after_val]; grind
      have h1 := (up_check h c.1 (least := []) trivial rows).2 rfl
      have h2 (j : Nat) : Near (fun i => cond (Nat.beq k j) (x.val (y i)) (y i j)) fun i => y i j := by
        cases e : Nat.beq k j
        · exact Null.zero.eq fun i => by show (0 : K) = y i j - y i j; grind
        · cases Nat.eq_of_beq_eq_true e
          exact h1.neg.eq fun i => by show - (y i k - x.val (y i)) = x.val (y i) - y i k; grind
      have h3 (j : Nat) : Tame (fun i => cond (Nat.beq k j) (x.val (y i)) (y i j)) := by
        cases Nat.beq k j
        · exact h j
        · exact tame_val h x
      have h4 := settle h zero hz l (done ++ [(k, x)]) c.2 fun j => by
        have h5 := near_val h3 h h2 ((Tree.var j).after done)
        refine (Null.add h5 (near j)).eq fun i => ?_
        simp only [after_last, put_val]; grind
      simpa [places] using h4

theorem all_iff {α : Type} {p : α → Prop} : (r : List α) → (All p r ↔ ∀ t, t ∈ r → p t)
  | [] => ⟨fun _ _ h => absurd h (List.not_mem_nil), fun _ => trivial⟩
  | a :: r => by
      constructor
      · exact fun h t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ h.1) ((all_iff r).mp h.2 t)
      · exact fun h => ⟨h a (List.mem_cons_self ..), (all_iff r).mpr fun t ht => h t (List.mem_cons_of_mem _ ht)⟩

/-- What stays the same along the motions may be shown where their unknowns rest. -/
theorem turned (archimedean : Archimedean K) (x : Nat → K) (l : List (Nat × Nat)) (m : Moves) (least zero : List Tree) (d : Tree)
    (s : List Solved) (A B n : Nat) (p q : List (Nat × List Nat × Terms)) (h1 : keeps A l m (d :: (least ++ zero)) = true)
    (h2 : settles (zero ++ resting m) [] s = true)
    (h3 : check (least.map (·.after (places s))) ((zero ++ resting m).map (·.after (places s))) (d.after (places s)) B n p q = true)
    (hl : All (fun t => 0 ≤ t.val x) least) (hz : All (fun t => t.val x = 0) zero) : 0 ≤ d.val x := by
  simp only [keeps, Bool.and_eq_true, List.all_eq_true] at h1
  obtain ⟨y, hy, keep, rest⟩ := orbit archimedean l (d :: (least ++ zero)) m (fun t ht a ha w => equal_zero ((h1.2 a ha).2 t ht) w)
    (fun a ha j hj w => speed_zero (List.all_eq_true.mpr fun e he => by
      have h4 := (h1.2 a ha).1 e he
      simp only [Bool.not_eq_true']
      cases e' : Nat.beq j e.1
      · rfl
      · obtain ⟨z, hz, h5⟩ := List.any_eq_true.mp h4
        cases Nat.eq_of_beq_eq_true e'; rw [Nat.eq_of_beq_eq_true h5] at hj
        exact absurd (List.mem_map_of_mem hz) hj) w) h1.1 x
  have none : ∀ t, t ∈ zero ++ resting m → Null fun i => t.val (y i) := fun t ht => by
    rcases List.mem_append.mp ht with ht | ht
    · refine (keep t (List.mem_cons_of_mem _ (List.mem_append_right _ ht))).eq fun i => ?_
      rw [(all_iff zero).mp hz t ht]; grind
    · exact rest t ht
  have near := settle hy (zero ++ resting m) none s [] h2 fun j => Null.zero.eq fun i => by
    show (0 : K) = y i j - y i j; grind
  rw [List.nil_append] at near
  have close (t : Tree) : Near (fun i => (t.after (places s)).val (y i)) fun i => t.val (y i) :=
    (near_val (x := fun i j => ((Tree.var j).after (places s)).val (y i)) (fun j => tame_val hy _) hy near t).eq fun i => by simp only [after_val (y i) (places s) t]
  have h4 := (up_check hy h3 ((all_iff _).mpr fun t ht => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
      have h5 := keep r (List.mem_cons_of_mem _ (List.mem_append_left _ hr))
      have h6 : Up fun _ : Nat => r.val x := Up.of fun _ => (all_iff least).mp hl r hr
      refine Up.near (Tame.const _) (tame_val hy _) (((close r).add h5).neg.eq fun i => ?_) h6
      grind) ((all_iff _).mpr fun t ht => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
      exact ((close r).add (none r hr)).eq fun i => by grind)).1
  exact Up.limit (((close d).add (keep d (List.mem_cons_self ..))).eq fun i => by grind) h4
end
end Nietslov.Squares
