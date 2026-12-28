/- What the least and the largest value of an expression say about its powers. -/
namespace Nietslov.Range
open Lean.Grind Nietslov.Squares

section
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem pow_nonneg {a : K} (h : 0 ≤ a) : (n : Nat) → 0 ≤ a ^ n
  | 0 => by rw [Semiring.pow_zero]; exact Std.le_of_lt OrderedRing.zero_lt_one
  | n + 1 => by rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg (pow_nonneg h n) h
theorem pow_le {a b : K} (h : 0 ≤ a) (g : a ≤ b) : (n : Nat) → a ^ n ≤ b ^ n
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero]; exact Std.le_refl _
  | n + 1 => by
      have h1 := pow_le h g n
      have h2 := OrderedRing.mul_nonneg (pow_nonneg h n) (show 0 ≤ b - a by grind)
      have h3 := OrderedRing.mul_nonneg (show 0 ≤ b ^ n - a ^ n by grind) (show 0 ≤ b by grind)
      rw [Semiring.pow_succ, Semiring.pow_succ]; grind
theorem twice {a : K} : (n : Nat) → a ^ (2 * n) = (a * a) ^ n
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero]
  | n + 1 => by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 from rfl, Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ, twice n]; grind
theorem even {a : K} (n : Nat) : (0 - a) ^ (2 * n) = a ^ (2 * n) := by
  rw [twice, twice]; congr 1; grind
theorem even_nonneg {a : K} (n : Nat) : 0 ≤ a ^ (2 * n) := by
  rw [twice]; exact pow_nonneg (by have := OrderedRing.sq_nonneg (a := a); grind) n
theorem odd_mono {a b : K} (g : a ≤ b) (n : Nat) : a ^ (2 * n + 1) ≤ b ^ (2 * n + 1) := by
  by_cases h : 0 ≤ a
  · exact pow_le h g _
  · by_cases h1 : 0 ≤ b
    · have h2 := pow_nonneg (show 0 ≤ 0 - a by grind) (2 * n + 1)
      have h3 := pow_nonneg h1 (2 * n + 1)
      rw [odd] at h2; grind
    · have := pow_le (show 0 ≤ 0 - b by grind) (show 0 - b ≤ 0 - a by grind) (2 * n + 1)
      rw [odd, odd] at this; grind

variable {a b x v : K}
theorem odd_low (n : Nat) (h : a ≤ x) (g : v ≤ a ^ (2 * n + 1)) : v ≤ x ^ (2 * n + 1) := Std.le_trans g (odd_mono h n)
theorem odd_high (n : Nat) (h : x ≤ b) (g : b ^ (2 * n + 1) ≤ v) : x ^ (2 * n + 1) ≤ v := Std.le_trans (odd_mono h n) g
/-- An even power of something that is never negative, never positive, or between these ends. -/
theorem even_low (n : Nat) (h : a ≤ x) (h0 : 0 ≤ a) (g : v ≤ a ^ (2 * n)) : v ≤ x ^ (2 * n) := Std.le_trans g (pow_le h0 h _)
theorem even_low_neg (n : Nat) (h : x ≤ b) (h0 : b ≤ 0) (g : v ≤ b ^ (2 * n)) : v ≤ x ^ (2 * n) := by
  have := pow_le (show 0 ≤ 0 - b by grind) (show 0 - b ≤ 0 - x by grind) (2 * n)
  rw [even, even] at this; exact Std.le_trans g this
theorem even_high (n : Nat) (h : a ≤ x) (h1 : x ≤ b) (g : a ^ (2 * n) ≤ v) (g1 : b ^ (2 * n) ≤ v) : x ^ (2 * n) ≤ v := by
  by_cases h0 : 0 ≤ x
  · exact Std.le_trans (pow_le h0 h1 _) g1
  · have := pow_le (show 0 ≤ 0 - x by grind) (show 0 - x ≤ 0 - a by grind) (2 * n)
    rw [even, even] at this; exact Std.le_trans this g
/-- What a bound on a square says. -/
theorem square_high (n : Nat) (h : x * x ≤ b) (g : b ^ n ≤ v) : x ^ (2 * n) ≤ v := by
  rw [twice]
  exact Std.le_trans (pow_le (by have := OrderedRing.sq_nonneg (a := x); grind) h n) g
theorem within (h : x * x ≤ v) (h0 : 0 ≤ b) (g : v ≤ b * b) (e : a ≤ 0 - b) : a ≤ x ∧ x ≤ b := by
  constructor
  · by_cases h1 : 0 - b ≤ x
    · exact Std.le_trans e h1
    · have := OrderedRing.mul_nonneg (show 0 ≤ 0 - b - x by grind) (show 0 ≤ b by grind)
      have := OrderedRing.mul_pos (show 0 < 0 - b - x by grind) (show 0 < 0 - b - x by grind)
      grind
  · by_cases h1 : x ≤ b
    · exact h1
    · have := OrderedRing.mul_nonneg (show 0 ≤ x - b by grind) h0
      have := OrderedRing.mul_pos (show 0 < x - b by grind) (show 0 < x - b by grind)
      grind
end
end Nietslov.Range
