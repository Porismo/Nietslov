/-!
Facts about signs in any ordered field of characteristic zero, for the
turning points that Nietslov exports. A certificate solves its equations,
reads each condition as the sign of a polynomial in the remaining
coordinate and decides every sign on pieces of the line between rational
cut points. An irrational turning point is a root of a polynomial between
two rationals, where the signs of other polynomials are read the same way.
Generated proofs refer to these lemmas by name.
-/
set_option linter.unusedSectionVars false

namespace Nietslov.Signs
variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
open Lean.Grind

theorem pow_pos {a : K} (h : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by grind
  | n + 1 => by
    have := OrderedRing.mul_pos (pow_pos h n) h
    grind

theorem pow_nonneg {a : K} (h : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => by grind
  | n + 1 => by
    have := OrderedRing.mul_nonneg (pow_nonneg h n) h
    grind

theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := OrderedRing.mul_pos ha hb

theorem mul_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  OrderedRing.mul_nonneg ha hb

theorem sq_pos {a : K} (h : a ≠ 0) : 0 < a ^ 2 := OrderedRing.sq_pos h

theorem ne_pos {q : K} (h : 0 < q) : q ≠ 0 := (Std.ne_of_lt h).symm

theorem ne_neg {q : K} (h : q < 0) : q ≠ 0 := Std.ne_of_lt h

theorem nonneg_pos {q : K} (h : 0 < q) : 0 ≤ q := Std.le_of_lt h

theorem mul_ne {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro z
  have : a * b * b⁻¹ * a⁻¹ = 1 := by grind
  grind

theorem pow_ne {a : K} (h : a ≠ 0) : ∀ n : Nat, a ^ n ≠ 0
  | 0 => by grind
  | n + 1 => by
    have := mul_ne (pow_ne h n) h
    grind

theorem nonneg_le {a b : K} (h : a < b) : a ≤ b := Std.le_of_lt h

theorem zero_mul {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  apply Classical.byContradiction
  intro hn
  exact mul_ne (fun z => hn (Or.inl z)) (fun z => hn (Or.inr z)) h

theorem zero_pow {a : K} {n : Nat} (h : a ^ n = 0) : a = 0 :=
  Classical.byContradiction fun hn => pow_ne hn n h

theorem split (t c : K) : t ≤ c ∨ c ≤ t := Std.le_total

theorem cases (t c : K) : t < c ∨ t = c ∨ c < t := Std.lt_trichotomy t c

/-- A coordinate solved from an equation that is linear in it. -/
theorem solve {a b x : K} (h : a * x + b = 0) (ha : a ≠ 0) : x = -b / a := by grind

/-- Multiplying by a nonzero square keeps a sign. -/
theorem rule_pos {e n d : K} (h : 0 < e) (k : e * d = n) (hd : d ≠ 0) : 0 < n * d := by
  subst k
  have := OrderedRing.mul_pos h (OrderedRing.sq_pos hd)
  grind

theorem rule_nonneg {e n d : K} (h : 0 ≤ e) (k : e * d = n) : 0 ≤ n * d := by
  subst k
  have := OrderedRing.mul_nonneg h (OrderedRing.sq_nonneg (a := d))
  grind

theorem rule_ne {e n d : K} (h : e ≠ 0) (k : e * d = n) (hd : d ≠ 0) : n * d ≠ 0 := by
  subst k
  have := mul_ne (mul_ne h hd) hd
  grind

theorem rule_zero {e n d : K} (h : e = 0) (k : e * d = n) : n = 0 := by grind

theorem ne_of_scaled {e d n : K} (k : e * d = n) (hn : n ≠ 0) : e ≠ 0 := by
  intro z
  subst z
  grind

theorem nonneg_of_scaled {e d p : K} (k : e * d = p) (hp : 0 ≤ p) (hd : 0 < d) : 0 ≤ e := by
  apply Classical.byContradiction
  intro hn
  have hl : e < 0 := by grind
  have := OrderedRing.mul_neg_of_neg_of_pos hl hd
  grind

theorem pos_of_scaled {e d p : K} (k : e * d = p) (hp : 0 < p) (hd : 0 < d) : 0 < e := by
  apply Classical.byContradiction
  intro hn
  have hl : 0 ≤ -e := by grind
  have := OrderedRing.mul_nonneg hl (Std.le_of_lt hd)
  grind

/-- A quotient has the sign of its numerator times its denominator. -/
theorem pos_of_sign {e d n : K} (k : e * d = n) (hd : d ≠ 0) (h : 0 < n * d) : 0 < e :=
  pos_of_scaled (p := n * d) (d := d ^ 2) (by grind) h (sq_pos hd)

theorem nonneg_of_sign {e d n : K} (k : e * d = n) (hd : d ≠ 0) (h : 0 ≤ n * d) : 0 ≤ e :=
  nonneg_of_scaled (p := n * d) (d := d ^ 2) (by grind) h (sq_pos hd)

theorem sq_nonneg (a : K) : 0 ≤ a ^ 2 := by
  have := OrderedRing.sq_nonneg (a := a)
  grind

theorem eq_mul_pos {q c p : K} (k : q = c * p) (hc : 0 < c) (hp : 0 < p) : 0 < q := by
  subst k
  exact OrderedRing.mul_pos hc hp

theorem eq_mul_neg {q c p : K} (k : q = c * p) (hc : c < 0) (hp : 0 < p) : q < 0 := by
  subst k
  exact OrderedRing.mul_neg_of_neg_of_pos hc hp

/-- Between `-w` and `w` the values of a function and its difference quotients
are no larger than `m` and `s`. -/
structure Tame (w : K) (f : K → K) (m s : K) : Prop where
  size : ∀ u, -w ≤ u → u ≤ w → -m ≤ f u ∧ f u ≤ m
  slope : ∀ u v, -w ≤ u → u ≤ w → -w ≤ v → v ≤ w →
    ∃ q, f u - f v = (u - v) * q ∧ -s ≤ q ∧ q ≤ s

theorem size_mul {a b c d : K} (ha : -c ≤ a ∧ a ≤ c) (hb : -d ≤ b ∧ b ≤ d) :
    -(c * d) ≤ a * b ∧ a * b ≤ c * d := by
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ c - a by grind) (show 0 ≤ d + b by grind)
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ c + a by grind) (show 0 ≤ d - b by grind)
  have h3 := OrderedRing.mul_nonneg (show 0 ≤ c - a by grind) (show 0 ≤ d - b by grind)
  have h4 := OrderedRing.mul_nonneg (show 0 ≤ c + a by grind) (show 0 ≤ d + b by grind)
  constructor <;> grind

theorem tame (w c n : K) (h : -n ≤ c ∧ c ≤ n) : Tame w (fun _ => c) n 0 :=
  ⟨fun _ _ _ => h, fun _ _ _ _ _ _ => ⟨0, by grind, by grind, by grind⟩⟩

theorem Tame.step {w m s : K} {f : K → K} (g : Tame w f m s) (c n : K) (h : -n ≤ c ∧ c ≤ n) :
    Tame w (fun u => c + u * f u) (n + w * m) (m + w * s) := by
  constructor
  · intro u l r
    have := size_mul ⟨l, r⟩ (g.size u l r)
    constructor <;> grind
  · intro u v ul ur vl vr
    obtain ⟨q, e, low, high⟩ := g.slope u v ul ur vl vr
    have a := g.size u ul ur
    have b := size_mul ⟨vl, vr⟩ ⟨low, high⟩
    refine ⟨f u + v * q, ?_, by grind, by grind⟩
    have : c + u * f u - (c + v * f v) = (u - v) * f u + v * (f u - f v) := by grind
    rw [this, e]
    grind

/-- A polynomial whose linear term outweighs the others has one zero at most. -/
theorem Tame.alone {w m s : K} {f : K → K} (g : Tame w f m s) {a c u v : K}
    (hc : w * (m + (m + w * s)) < c ∨ w * (m + (m + w * s)) < -c)
    (hu : -w ≤ u ∧ u ≤ w) (hv : -w ≤ v ∧ v ≤ w)
    (zu : a + u * (c + u * f u) = 0) (zv : a + v * (c + v * f v) = 0) : u = v := by
  obtain ⟨q, e, low, high⟩ := g.slope u v hu.1 hu.2 hv.1 hv.2
  have b := g.size u hu.1 hu.2
  have d := size_mul hu b
  have r := size_mul hv ⟨low, high⟩
  have t := size_mul hv (show -(m + w * s) ≤ f u + v * q ∧ f u + v * q ≤ m + w * s by
    constructor <;> grind)
  have k : (u - v) * (c + (u * f u + v * (f u + v * q))) = 0 := by
    have : (u - v) * (c + (u * f u + v * (f u + v * q))) = a + u * (c + u * f u) -
        (a + v * (c + v * f v)) - v * v * ((f u - f v) - (u - v) * q) := by grind
    rw [this, zu, zv, e]
    grind
  rcases zero_mul k with z | z
  · grind
  · rcases hc with hc | hc <;> grind

end Nietslov.Signs
