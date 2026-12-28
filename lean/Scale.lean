
/- A common factor. If rows and objective only gain powers of a positive
factor on the unknowns, then a sum of unknowns may be one. -/
namespace Nietslov.Squares
open Lean.Grind Lean.Grind.CommRing

/-- The power of the factor that this unknown gains. -/
def power (w : List (Nat × Int)) (i : Nat) : Int := w.foldr (fun x k => cond (Nat.beq i x.1) x.2 k) 0
/-- The power that an expression gains, if all of its terms gain the same. -/
def Tree.weight (w : List (Nat × Int)) : Tree → Int
  | .num _ => 0
  | .var i => power w i
  | .add a _ | .sub a _ | .over a _ => a.weight w
  | .mul a b => a.weight w + b.weight w
  | .pow a k => k * a.weight w
def Tree.even (w : List (Nat × Int)) : Tree → Bool
  | .num _ | .var _ => true
  | .add a b | .sub a b => a.even w && b.even w && decide (a.weight w = b.weight w)
  | .mul a b => a.even w && b.even w
  | .over a _ | .pow a _ => a.even w

section
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Lean.Grind.Field K]

noncomputable def scale (w : List (Nat × Int)) (f : K) (x : Nat → K) (i : Nat) : K := x i * f ^ power w i

theorem scale_val {w : List (Nat × Int)} {f : K} (hf : f ≠ 0) (x : Nat → K) : (t : Tree) → t.even w = true →
    t.val (scale w f x) = t.val x * f ^ t.weight w
  | .num n, _ => by show (Tree.num n).val x = _ * f ^ (0 : Int); rw [Field.zpow_zero, Semiring.mul_one]
  | .var i, _ => rfl
  | .add a b, h => by
      simp only [Tree.even, Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 := scale_val hf x a h.1.1; have h2 := scale_val hf x b h.1.2
      rw [← h.2] at h2
      show a.val (scale w f x) + b.val (scale w f x) = (a.val x + b.val x) * f ^ a.weight w
      rw [h1, h2, Semiring.right_distrib]
  | .sub a b, h => by
      simp only [Tree.even, Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 := scale_val hf x a h.1.1; have h2 := scale_val hf x b h.1.2
      rw [← h.2] at h2
      show a.val (scale w f x) - b.val (scale w f x) = (a.val x - b.val x) * f ^ a.weight w
      rw [h1, h2]; grind
  | .mul a b, h => by
      simp only [Tree.even, Bool.and_eq_true] at h
      show a.val (scale w f x) * b.val (scale w f x) = a.val x * b.val x * f ^ (a.weight w + b.weight w)
      rw [scale_val hf x a h.1, scale_val hf x b h.2, Field.zpow_add hf]; grind
  | .over a n, h => by
      show a.val (scale w f x) / OfNat.ofNat (n + 1) = a.val x / OfNat.ofNat (n + 1) * f ^ a.weight w
      rw [scale_val hf x a h, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  | .pow a k, h => by
      have h1 := scale_val hf x a h
      show a.val (scale w f x) ^ k = a.val x ^ k * f ^ (k * a.weight w)
      rw [h1, CommSemiring.mul_pow]
      congr 1
      clear h1 h
      induction k with
      | zero => rw [Semiring.pow_zero]; simp only [Int.natCast_zero, Int.zero_mul, Field.zpow_zero]
      | succ k ih =>
        rw [Semiring.pow_succ, ih, ← Field.zpow_add hf]
        congr 1; rw [Int.natCast_add_one, Int.add_mul, Int.one_mul]

variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem zpow_pos {f : K} (hf : 0 < f) (m : Int) : 0 < f ^ m := by
  have pos : (k : Nat) → 0 < f ^ k := fun k => by
    induction k with
    | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
    | succ k ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih hf
  cases m with
  | ofNat k => show 0 < f ^ ((k : Nat) : Int); rw [Field.zpow_natCast]; exact pos k
  | negSucc k => rw [Int.negSucc_eq, ← Int.natCast_add_one, Field.zpow_neg, Field.zpow_natCast]; exact Field.IsOrdered.inv_pos_iff.mpr (pos _)

/-- A point where the sum is one. Every row holds, and p has the same value. -/
theorem scaled (x : Nat → K) (w : List (Nat × Int)) (least strict zero : List Tree) (s p : Tree)
    (h : (decide (s.weight w = -1) && decide (p.weight w = 0) && (s :: p :: (least ++ strict ++ zero)).all (·.even w)) = true)
    (hs : 0 < s.val x) (h1 : All (fun t => 0 ≤ t.val x) least) (h2 : All (fun t => 0 < t.val x) strict)
    (h3 : All (fun t => t.val x = 0) zero) :
    ∃ y : Nat → K, All (fun t => 0 ≤ t.val y) least ∧ All (fun t => 0 < t.val y) strict ∧ All (fun t => t.val y = 0) zero ∧
      s.val y = 1 ∧ p.val y = p.val x := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_append] at h
  obtain ⟨⟨hw, hp⟩, es, ep, ⟨e1, e2⟩, e3⟩ := h
  have hf : s.val x ≠ 0 := by grind
  have each {q r : Tree → Prop} (hq : ∀ t : Tree, t.even w = true → q t → r t) : (l : List Tree) → l.all (·.even w) = true → All q l → All r l := fun l => by
    induction l with
    | nil => exact fun _ _ => trivial
    | cons t l ih =>
      intro e g
      simp only [List.all_cons, Bool.and_eq_true] at e
      exact ⟨hq t e.1 g.1, ih e.2 g.2⟩
  refine ⟨scale w (s.val x) x, each (fun t e g => ?_) least e1 h1, each (fun t e g => ?_) strict e2 h2, each (fun t e g => ?_) zero e3 h3, ?_, ?_⟩
  · rw [scale_val hf x t e]; exact OrderedRing.mul_nonneg g (Std.le_of_lt (zpow_pos hs _))
  · rw [scale_val hf x t e]; exact OrderedRing.mul_pos g (zpow_pos hs _)
  · rw [scale_val hf x t e, g, Semiring.zero_mul]
  · rw [scale_val hf x s es, hw, Field.zpow_neg_one, Field.mul_inv_cancel hf]
  · rw [scale_val hf x p ep, hp, Field.zpow_zero, Semiring.mul_one]
end
end Nietslov.Squares
