/-! Zeros of polynomials in one unknown over any field with the rational
numbers: a product vanishes with one of its factors, and a polynomial whose
coefficients are not negative on a piece of the line has no zero there. -/
set_option linter.unusedSectionVars false
namespace Nietslov.Zeros
section
open Lean.Grind
variable {K : Type} [Field K]

theorem split {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by grind
theorem power {a : K} {k : Nat} (h : a ^ k = 0) : a = 0 := by
  induction k with
  | zero => rw [Semiring.pow_zero] at h; grind
  | succ k ih => rw [Semiring.pow_succ] at h; exact (split h).elim ih id

/-- One equation a*y + b = 0 leaves y free or has one solution. -/
theorem solve (f : K → K) (a b : K) (h : ∀ y, f y = a * y + b) (both : a = 0 → b = 0) :
    ∃ y, f y = 0 := by
  by_cases e : a = 0
  · exact ⟨0, by rw [h, e, both e]; grind⟩
  · exact ⟨-b * a⁻¹, by rw [h]; grind⟩

attribute [local instance] Semiring.natCast
variable [IsCharP K 0] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

/-- `c0*w^n + c1*u*w^(n-1) + … + cn*u^n` -/
def blend (u w : K) : List Nat → K
  | [] => 0
  | c :: l => (c : K) * w ^ l.length + u * blend u w l

theorem cast_nonneg (c : Nat) : (0 : K) ≤ (c : K) := by
  induction c with
  | zero => grind
  | succ c ih => grind
theorem cast_pos {c : Nat} (h : 0 < c) : (0 : K) < (c : K) := by
  cases c with
  | zero => contradiction
  | succ c => have := cast_nonneg (K := K) c; grind
theorem pow_nonneg {a : K} (h : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih h
theorem pow_pos {a : K} (h : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih h

theorem blend_nonneg {u w : K} (hu : 0 ≤ u) (hw : 0 ≤ w) (l : List Nat) : 0 ≤ blend u w l := by
  induction l with
  | nil => simp only [blend]; grind
  | cons c l ih =>
    have a := OrderedRing.mul_nonneg (cast_nonneg c) (pow_nonneg hw l.length)
    have b := OrderedRing.mul_nonneg hu ih
    simp only [blend]; grind

/-- A polynomial with such coefficients has no zero where neither u nor w is
negative and not both vanish. -/
theorem blend_pos {u w : K} (hu : 0 ≤ u) (hw : 0 ≤ w) (h : 0 < u + w) {c d : Nat} (l : List Nat)
    (hc : 0 < c) (hd : 0 < d) : 0 < blend u w (c :: (l ++ [d])) := by
  have last : 0 < u → 0 < blend u w (l ++ [d]) := by
    intro h
    induction l with
    | nil =>
      have := cast_pos (K := K) hd
      simp only [List.nil_append, blend, List.length_nil, Semiring.pow_zero]; grind
    | cons e l ih =>
      have a := OrderedRing.mul_nonneg (cast_nonneg e) (pow_nonneg hw (l ++ [d]).length)
      have b := OrderedRing.mul_pos h ih
      simp only [List.cons_append, blend]; grind
  simp only [blend]
  by_cases z : 0 < u
  · have a := OrderedRing.mul_nonneg (cast_nonneg c) (pow_nonneg hw (l ++ [d]).length)
    have b := OrderedRing.mul_pos z (last z)
    grind
  · have a := OrderedRing.mul_pos (cast_pos hc) (pow_pos (show 0 < w by grind) (l ++ [d]).length)
    have b := OrderedRing.mul_nonneg hu (blend_nonneg hu hw (l ++ [d]))
    grind
end
end Nietslov.Zeros
open Nietslov.Zeros
