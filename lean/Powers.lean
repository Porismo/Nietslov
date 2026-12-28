/- Sums of products of positive numbers. Quotients whose product is one add up
to at least their number, and rows may take the place of some of them. -/
namespace Nietslov.Powers
open Lean.Grind Lean.Grind.CommRing Nietslov.Squares

/-- Whole numbers n and m, and the exponents above and below a line: n times
the quotient of m above and n below. -/
abbrev Items := List (Nat × Nat × List Nat × List Nat)
/-- Whole numbers n and m, and the exponents beside m. -/
abbrev Side := List (Nat × Nat × List Nat)
/-- A multiplier, and a term that is at least the sum of the others. -/
abbrev Rows := List (Nat × Nat × List Nat × Side)

def add : List Nat → List Nat → List Nat
  | a :: s, b :: t => (a + b) :: add s t
  | [], t => t
  | s, [] => s

/-- The exponents of all products together, each as often as its number says. -/
def load (f : List Nat × List Nat → List Nat) (l : Items) : List Nat :=
  l.foldr (fun t s => add ((f t.2.2).map (t.1 * ·)) s) []
def upper (l : Items) : Nat := l.foldr (fun t s => t.2.1 ^ t.1 * s) 1
def lower (l : Items) : Nat := l.foldr (fun t s => t.1 ^ t.1 * s) 1
def amount (l : Items) : Nat := l.foldr (fun t n => t.1 + n) 0
def count (s : Side) : Nat := s.foldr (fun t n => t.1 + n) 0
def parts (s : Side) : Nat := s.foldr (fun t n => t.2.1 + n) 0
def over (c : Nat) (big : List Nat) (s : Side) : Items := s.map fun t => (t.1, c * t.2.1, t.2.2, big)
def items (rows : Rows) : Items := rows.flatMap fun r => over r.1 r.2.2.1 r.2.2.2

/-- All powers cancel in the product of all quotients. -/
def even (l : Items) : Bool :=
  l.all (fun t => decide (0 < t.1 ∧ 0 < t.2.1)) && decide (load Prod.fst l = load Prod.snd l)
/-- The numbers of a row add up to its first term. -/
def full (rows : Rows) : Bool := rows.all fun r => decide (count r.2.2.2 = r.1 * r.2.1)

section
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

def total (l : List K) : K := l.foldr (fun a s => a + s) 0
def whole (l : List K) : K := l.foldr (fun a s => a * s) 1

theorem whole_pos : (l : List K) → (∀ a ∈ l, 0 < a) → 0 < whole l
  | [], _ => OrderedRing.zero_lt_one
  | a :: l, h => OrderedRing.mul_pos (h a (by simp)) (whole_pos l fun b hb => h b (by simp [hb]))
theorem total_split (a : K) (t : List K) : (s : List K) → total (s ++ a :: t) = a + total (s ++ t)
  | [] => rfl
  | b :: s => by
      have := total_split a t s
      show b + total (s ++ a :: t) = a + (b + total (s ++ t))
      grind
theorem whole_split (a : K) (t : List K) : (s : List K) → whole (s ++ a :: t) = a * whole (s ++ t)
  | [] => rfl
  | b :: s => by
      have := whole_split a t s
      show b * whole (s ++ a :: t) = a * (b * whole (s ++ t))
      grind
theorem small : (l : List K) → (∀ a ∈ l, 0 < a) → (∀ a ∈ l, a ≤ 1) → whole l ≤ 1
  | [], _, _ => Std.le_refl _
  | a :: l, h, g => by
      have h1 := whole_pos l fun b hb => h b (by simp [hb])
      have h2 := small l (fun b hb => h b (by simp [hb])) (fun b hb => g b (by simp [hb]))
      have h3 := g a (by simp)
      have h4 := OrderedRing.mul_nonneg (a := 1 - a) (b := whole l) (by grind) (Std.le_of_lt h1)
      show a * whole l ≤ 1
      grind
theorem large : (l : List K) → (∀ a ∈ l, 1 ≤ a) → ((l.length : Nat) : K) ≤ total l
  | [], _ => by show ((0 : Nat) : K) ≤ 0; rw [Semiring.natCast_zero]; exact Std.le_refl _
  | a :: l, h => by
      have h1 := large l fun b hb => h b (by simp [hb])
      have h2 := h a (by simp)
      show ((l.length + 1 : Nat) : K) ≤ a + total l
      rw [Semiring.natCast_add, Semiring.natCast_one]
      grind

/-- Positive numbers whose product is at least one add up to their number. Two
of them, one above and one below one, may be replaced by one and their product. -/
theorem means : (n : Nat) → (l : List K) → l.length = n → (∀ a ∈ l, 0 < a) → 1 ≤ whole l → (n : K) ≤ total l
  | 0, l, h, _, _ => by
      cases List.eq_nil_of_length_eq_zero h
      show ((0 : Nat) : K) ≤ 0
      rw [Semiring.natCast_zero]; exact Std.le_refl _
  | n + 1, l, h, pos, p => by
      by_cases g : ∀ a ∈ l, 1 ≤ a
      · exact h ▸ large l g
      · obtain ⟨b, hb, g⟩ : ∃ b, b ∈ l ∧ ¬ 1 ≤ b := by simpa using g
        have b1 : b < 1 := by grind
        have b0 := pos b hb
        obtain ⟨s, t, rfl⟩ := List.append_of_mem hb
        have pos' : ∀ a ∈ s ++ t, 0 < a := fun a ha => pos a (by simp at ha ⊢; grind)
        rw [whole_split] at p
        by_cases g : ∀ a ∈ s ++ t, a ≤ 1
        · have h1 := small _ pos' g
          have h2 := OrderedRing.mul_nonneg (a := b) (b := 1 - whole (s ++ t)) (Std.le_of_lt b0) (by grind)
          exfalso
          grind
        · obtain ⟨a, ha, g⟩ : ∃ a, a ∈ s ++ t ∧ ¬ a ≤ 1 := by simpa using g
          have a1 : 1 < a := by grind
          have a0 := pos' a ha
          obtain ⟨u, v, e⟩ := List.append_of_mem ha
          rw [e] at pos' p
          rw [whole_split] at p
          rw [total_split, e, total_split]
          have h1 : (s ++ t).length = (u ++ a :: v).length := by rw [e]
          have h2 := means n ((b * a) :: (u ++ v))
            (by simp at h h1 ⊢; omega)
            (by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact OrderedRing.mul_pos b0 a0
              · exact pos' x (by simp at hx ⊢; grind))
            (by show 1 ≤ b * a * whole (u ++ v); grind)
          have h3 : ((n : Nat) : K) ≤ b * a + total (u ++ v) := h2
          have h4 := OrderedRing.mul_pos (a := 1 - b) (b := a - 1) (by grind) (by grind)
          rw [Semiring.natCast_add, Semiring.natCast_one]
          grind

/-- A product of powers, given by its exponents. -/
def mono : List K → List Nat → K
  | z :: zs, e :: es => z ^ e * mono zs es
  | _, _ => 1

theorem mono_nil : (zs : List K) → mono zs [] = 1
  | [] => rfl
  | _ :: _ => rfl
theorem mono_add : (zs : List K) → (s t : List Nat) → mono zs (add s t) = mono zs s * mono zs t
  | [], s, t => by
      have h : (l : List Nat) → mono ([] : List K) l = 1 := fun l => by cases l <;> rfl
      rw [h, h, h]; grind
  | z :: zs, [], t => by rw [mono_nil]; show mono (z :: zs) t = _; grind
  | z :: zs, a :: s, [] => by rw [mono_nil]; show mono (z :: zs) (a :: s) = _; grind
  | z :: zs, a :: s, b :: t => by
      show z ^ (a + b) * mono zs (add s t) = z ^ a * mono zs s * (z ^ b * mono zs t)
      rw [mono_add zs s t, Semiring.pow_add]; grind
theorem pow_twice (a : K) (m : Nat) : (n : Nat) → a ^ (m * n) = (a ^ m) ^ n
  | 0 => by rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | n + 1 => by rw [Nat.mul_succ, Semiring.pow_add, pow_twice a m n, Semiring.pow_succ]
theorem mono_scale (n : Nat) : (zs : List K) → (s : List Nat) → mono zs (s.map (n * ·)) = mono zs s ^ n
  | zs, [] => by rw [List.map_nil, mono_nil, Semiring.one_pow]
  | [], a :: s => by show (1 : K) = 1 ^ n; rw [Semiring.one_pow]
  | z :: zs, a :: s => by
      show z ^ (n * a) * mono zs (s.map (n * ·)) = (z ^ a * mono zs s) ^ n
      rw [mono_scale n zs s, CommSemiring.mul_pow, Nat.mul_comm, pow_twice]
theorem mono_pos : (zs : List K) → All (fun z => 0 < z) zs → (s : List Nat) → 0 < mono zs s
  | [], _, s => by cases s <;> exact OrderedRing.zero_lt_one
  | _ :: _, _, [] => OrderedRing.zero_lt_one
  | _ :: zs, h, _ :: s => OrderedRing.mul_pos (pow_pos h.1 _) (mono_pos zs h.2 s)
theorem cast_pos {n : Nat} (h : 0 < n) : 0 < ((n : Nat) : K) := OrderedRing.pos_natCast_of_pos n h
theorem over_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  by_cases h : 0 < a / b
  · exact h
  · have h1 := OrderedRing.mul_nonneg (a := b) (b := -(a / b)) (Std.le_of_lt hb) (by grind)
    have h2 : b * (a / b) = a := by grind
    grind

def quotient (zs : List K) (t : Nat × Nat × List Nat × List Nat) : K :=
  ((t.2.1 : Nat) : K) * mono zs t.2.2.1 / (((t.1 : Nat) : K) * mono zs t.2.2.2)
/-- Every quotient as often as its number says. -/
def spread (zs : List K) (l : Items) : List K := l.flatMap fun t => List.replicate t.1 (quotient zs t)
def worth (zs : List K) (l : Items) : K :=
  l.foldr (fun t s => ((t.2.1 : Nat) : K) * (mono zs t.2.2.1 / mono zs t.2.2.2) + s) 0

theorem total_app (t : List K) : (s : List K) → total (s ++ t) = total s + total t
  | [] => by show total t = 0 + total t; grind
  | a :: s => by
      have := total_app t s
      show a + total (s ++ t) = a + total s + total t
      grind
theorem whole_app (t : List K) : (s : List K) → whole (s ++ t) = whole s * whole t
  | [] => by show whole t = 1 * whole t; grind
  | a :: s => by
      have := whole_app t s
      show a * whole (s ++ t) = a * whole s * whole t
      grind
theorem total_rep (a : K) : (n : Nat) → total (List.replicate n a) = (n : K) * a
  | 0 => by show (0 : K) = ((0 : Nat) : K) * a; rw [Semiring.natCast_zero]; grind
  | n + 1 => by
      have := total_rep a n
      show a + total (List.replicate n a) = ((n + 1 : Nat) : K) * a
      rw [Semiring.natCast_add, Semiring.natCast_one]; grind
theorem whole_rep (a : K) : (n : Nat) → whole (List.replicate n a) = a ^ n
  | 0 => by rw [Semiring.pow_zero]; rfl
  | n + 1 => by
      have := whole_rep a n
      show a * whole (List.replicate n a) = a ^ (n + 1)
      rw [Semiring.pow_succ, this]; grind

/-- What `even` says about every item. -/
def Sound (l : Items) : Prop := ∀ t ∈ l, 0 < t.1 ∧ 0 < t.2.1

theorem spread_length (zs : List K) : (l : Items) → (spread zs l).length = amount l
  | [] => rfl
  | t :: l => by
      have := spread_length zs l
      show (List.replicate t.1 _ ++ spread zs l).length = t.1 + amount l
      rw [List.length_append, List.length_replicate, this]
theorem spread_total (zs : List K) (h : All (fun z => 0 < z) zs) : (l : Items) → Sound l → total (spread zs l) = worth zs l
  | [], _ => rfl
  | t :: l, g => by
      have h1 := cast_pos (K := K) (g t (by simp)).1
      have h2 := mono_pos zs h t.2.2.2
      have h3 : ((t.1 : Nat) : K) * quotient zs t = ((t.2.1 : Nat) : K) * (mono zs t.2.2.1 / mono zs t.2.2.2) := by
        unfold quotient
        generalize ((t.1 : Nat) : K) = n at *
        generalize ((t.2.1 : Nat) : K) = m at *
        generalize mono zs t.2.2.1 = a at *
        generalize mono zs t.2.2.2 = b at *
        grind
      show total (List.replicate t.1 (quotient zs t) ++ spread zs l) = _
      rw [total_app, total_rep, spread_total zs h l fun a ha => g a (by simp [ha]), h3]; rfl
theorem spread_whole (zs : List K) (h : All (fun z => 0 < z) zs) : (l : Items) → Sound l →
    whole (spread zs l) * (((lower l : Nat) : K) * mono zs (load Prod.snd l)) = ((upper l : Nat) : K) * mono zs (load Prod.fst l)
  | [], _ => by
      show (1 : K) * (((1 : Nat) : K) * mono zs []) = ((1 : Nat) : K) * mono zs []
      grind
  | t :: l, g => by
      have h1 := spread_whole zs h l fun a ha => g a (by simp [ha])
      have h2 := OrderedRing.mul_pos (cast_pos (K := K) (g t (by simp)).1) (mono_pos zs h t.2.2.2)
      have h3 : quotient zs t * (((t.1 : Nat) : K) * mono zs t.2.2.2) = ((t.2.1 : Nat) : K) * mono zs t.2.2.1 := by
        unfold quotient; grind
      have h4 : quotient zs t ^ t.1 * (((t.1 : Nat) : K) ^ t.1 * mono zs t.2.2.2 ^ t.1)
          = ((t.2.1 : Nat) : K) ^ t.1 * mono zs t.2.2.1 ^ t.1 := by
        rw [← CommSemiring.mul_pow, ← CommSemiring.mul_pow, h3, CommSemiring.mul_pow]
      show whole (List.replicate t.1 (quotient zs t) ++ spread zs l)
          * (((t.1 ^ t.1 * lower l : Nat) : K) * mono zs (add (t.2.2.2.map (t.1 * ·)) (load Prod.snd l)))
        = ((t.2.1 ^ t.1 * upper l : Nat) : K) * mono zs (add (t.2.2.1.map (t.1 * ·)) (load Prod.fst l))
      rw [whole_app, whole_rep, mono_add, mono_add, mono_scale, mono_scale, Semiring.natCast_mul, Semiring.natCast_mul,
        Semiring.natCast_pow, Semiring.natCast_pow]
      grind

theorem total_scale (s : K) : (l : List K) → total (l.map (s * ·)) = s * total l
  | [] => by show (0 : K) = s * 0; grind
  | a :: l => by
      have := total_scale s l
      show s * a + total (l.map (s * ·)) = s * (a + total l)
      grind
theorem whole_scale (s : K) : (l : List K) → whole (l.map (s * ·)) = s ^ l.length * whole l
  | [] => by show (1 : K) = s ^ 0 * 1; rw [Semiring.pow_zero]; grind
  | a :: l => by
      have := whole_scale s l
      show s * a * whole (l.map (s * ·)) = s ^ (l.length + 1) * (a * whole l)
      rw [Semiring.pow_succ, this]; grind

/-- The first quotients are scaled so that the product is one. -/
theorem balance (zs : List K) (h : All (fun z => 0 < z) zs) (aim l : Items) (e : even (aim ++ l) = true) {s : K} (p : 0 < s)
    (w : s ^ amount aim * ((upper (aim ++ l) : Nat) : K) = ((lower (aim ++ l) : Nat) : K)) :
    ((amount aim + amount l : Nat) : K) ≤ s * worth zs aim + worth zs l := by
  simp only [even, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at e
  obtain ⟨g, e⟩ := e
  have g1 : Sound aim := fun a ha => g a (by simp [ha])
  have g2 : Sound l := fun a ha => g a (by simp [ha])
  have here : (l : Items) → Sound l → ∀ a ∈ spread zs l, 0 < a := by
    intro l g a ha
    obtain ⟨t, ht, ha⟩ := List.mem_flatMap.mp ha
    rw [(List.mem_replicate.mp ha).2]
    have := g t ht
    exact over_pos (OrderedRing.mul_pos (cast_pos this.2) (mono_pos zs h _)) (OrderedRing.mul_pos (cast_pos this.1) (mono_pos zs h _))
  rw [← spread_total zs h aim g1, ← spread_total zs h l g2, ← total_scale, ← total_app, ← spread_length zs aim, ← spread_length zs l]
  refine means _ _ (by rw [List.length_append, List.length_map]) ?_ ?_
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact OrderedRing.mul_pos p (here aim g1 b hb)
    · exact here l g2 a ha
  · have h1 := spread_whole zs h (aim ++ l) g
    have h2 : (l : Items) → Sound l → 0 < lower l := fun l => by
      induction l with
      | nil => intro _; exact Nat.one_pos
      | cons t l ih =>
        intro g
        exact Nat.mul_pos (Nat.pow_pos (g t (by simp)).1) (ih fun a ha => g a (by simp [ha]))
    have h3 := OrderedRing.mul_pos (cast_pos (K := K) (h2 _ g)) (mono_pos zs h (load Prod.snd (aim ++ l)))
    have h4 : spread zs (aim ++ l) = spread zs aim ++ spread zs l := List.flatMap_append
    rw [e, h4, whole_app] at h1
    rw [whole_app, whole_scale, spread_length]
    have : s ^ amount aim * whole (spread zs aim) * whole (spread zs l) = 1 := by
      generalize whole (spread zs aim) = a at *
      generalize whole (spread zs l) = b at *
      generalize s ^ amount aim = t at *
      generalize mono zs (load Prod.snd (aim ++ l)) = m at *
      generalize ((lower (aim ++ l) : Nat) : K) = x at *
      generalize ((upper (aim ++ l) : Nat) : K) = y at *
      grind
    rw [this]; exact Std.le_refl _

def sum (zs : List K) (s : Side) : K := s.foldr (fun t e => ((t.2.1 : Nat) : K) * mono zs t.2.2 + e) 0
/-- What a row says about its terms. -/
def Holds (zs : List K) (r : Nat × Nat × List Nat × Side) : Prop := sum zs r.2.2.2 ≤ ((r.2.1 : Nat) : K) * mono zs r.2.2.1

theorem amount_app (t : Items) : (s : Items) → amount (s ++ t) = amount s + amount t
  | [] => by show amount t = 0 + amount t; omega
  | a :: s => by
      have := amount_app t s
      show a.1 + amount (s ++ t) = a.1 + amount s + amount t
      omega
theorem worth_app (zs : List K) (t : Items) : (s : Items) → worth zs (s ++ t) = worth zs s + worth zs t
  | [] => by show worth zs t = 0 + worth zs t; grind
  | a :: s => by
      have := worth_app zs t s
      show ((a.2.1 : Nat) : K) * (mono zs a.2.2.1 / mono zs a.2.2.2) + worth zs (s ++ t)
        = ((a.2.1 : Nat) : K) * (mono zs a.2.2.1 / mono zs a.2.2.2) + worth zs s + worth zs t
      grind
theorem amount_over (c : Nat) (big : List Nat) : (s : Side) → amount (over c big s) = count s
  | [] => rfl
  | t :: s => congrArg (t.1 + ·) (amount_over c big s)
theorem worth_over (zs : List K) (c : Nat) (big : List Nat) (h : 0 < mono zs big) :
    (s : Side) → worth zs (over c big s) * mono zs big = ((c : Nat) : K) * sum zs s
  | [] => by show (0 : K) * _ = _ * 0; grind
  | t :: s => by
      have h1 := worth_over zs c big h s
      have h2 : mono zs t.2.2 / mono zs big * mono zs big = mono zs t.2.2 := by grind
      show (((c * t.2.1 : Nat) : K) * (mono zs t.2.2 / mono zs big) + worth zs (over c big s)) * mono zs big
        = ((c : Nat) : K) * (((t.2.1 : Nat) : K) * mono zs t.2.2 + sum zs s)
      rw [Semiring.natCast_mul]; grind
theorem worth_items (zs : List K) (h : All (fun z => 0 < z) zs) :
    (rows : Rows) → full rows = true → All (Holds zs) rows → worth zs (items rows) ≤ ((amount (items rows) : Nat) : K)
  | [], _, _ => by show (0 : K) ≤ ((0 : Nat) : K); rw [Semiring.natCast_zero]; exact Std.le_refl _
  | r :: rows, e, g => by
      simp only [full, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at e
      have h1 := worth_items zs h rows e.2 g.2
      have h2 := mono_pos zs h r.2.2.1
      have h3 := worth_over zs r.1 r.2.2.1 h2 r.2.2.2
      have h4 : sum zs r.2.2.2 ≤ ((r.2.1 : Nat) : K) * mono zs r.2.2.1 := g.1
      have h5 := OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg (R := K) (a := r.1))
        (b := ((r.2.1 : Nat) : K) * mono zs r.2.2.1 - sum zs r.2.2.2) (by grind)
      show worth zs (over r.1 r.2.2.1 r.2.2.2 ++ items rows) ≤ ((amount (over r.1 r.2.2.1 r.2.2.2 ++ items rows) : Nat) : K)
      rw [worth_app, amount_app, amount_over, e.1, Semiring.natCast_add, Semiring.natCast_mul]
      by_cases h6 : worth zs (over r.1 r.2.2.1 r.2.2.2) ≤ ((r.1 : Nat) : K) * ((r.2.1 : Nat) : K)
      · grind
      · have := OrderedRing.mul_pos (a := worth zs (over r.1 r.2.2.1 r.2.2.2) - ((r.1 : Nat) : K) * ((r.2.1 : Nat) : K)) (by grind) h2
        grind

/-- Items that balance the rows are worth at least their number, up to the scale. -/
theorem rest (zs : List K) (h : All (fun z => 0 < z) zs) (aim : Items) (rows : Rows) (g : All (Holds zs) rows)
    (f : full rows = true) (e : even (aim ++ items rows) = true) {s : K} (p : 0 < s)
    (w : s ^ amount aim * ((upper (aim ++ items rows) : Nat) : K) = ((lower (aim ++ items rows) : Nat) : K)) :
    ((amount aim : Nat) : K) ≤ s * worth zs aim := by
  have h1 := balance zs h _ _ e p w
  have h2 := worth_items zs h rows f g
  rw [Semiring.natCast_add] at h1
  grind

/-- Expressions for such terms in the unknowns of a list. -/
def one : List Nat → List Nat → Expr
  | v :: vs, e :: es => .mul (.pow (.var v) e) (one vs es)
  | _, _ => .num 1
def term (n : Nat) (vs es : List Nat) : Expr := .mul (.num n) (one vs es)
def all (vs : List Nat) (s : Side) : Expr := s.foldr (fun t e => .add (term t.2.1 vs t.2.2) e) (.num 0)
def among (c : Nat → K) (vs : List Nat) : List K := vs.map c

theorem one_eq (c : Nat → K) : (vs es : List Nat) → run c (one vs es) = mono (among c vs) es
  | [], es => by
      show run c (Expr.num (1 : Nat)) = _
      rw [number, Semiring.natCast_one]
      cases es <;> rfl
  | _ :: _, [] => by
      show run c (Expr.num (1 : Nat)) = _
      rw [number, Semiring.natCast_one]; rfl
  | v :: vs, e :: es => by
      show c v ^ e * run c (one vs es) = c v ^ e * mono (among c vs) es
      rw [one_eq c vs es]
theorem term_eq (c : Nat → K) (n : Nat) (vs es : List Nat) :
    run c (term n vs es) = ((n : Nat) : K) * mono (among c vs) es := by
  show run c (Expr.num (n : Nat)) * run c (one vs es) = _
  rw [number, one_eq]
theorem all_eq (c : Nat → K) (vs : List Nat) : (s : Side) → run c (all vs s) = sum (among c vs) s
  | [] => run_zero c
  | t :: s => by
      show run c (term t.2.1 vs t.2.2) + run c (all vs s) = _
      rw [term_eq, all_eq c vs s]; rfl

section
variable [IsCharP K 0] (c : Nat → K)

theorem whole_nonneg {c : Nat → K} {t : Tree} (h : 0 ≤ t.val c) : 0 ≤ run c t.whole := by
  rw [t.clear c]; exact OrderedRing.mul_nonneg OrderedRing.natCast_nonneg h
theorem val_nonneg {c : Nat → K} {t : Tree} (h : 0 ≤ run c t.whole) : 0 ≤ t.val c := by
  rw [t.clear c] at h
  have h1 := cast_pos (K := K) t.by_pos
  by_cases g : 0 ≤ t.val c
  · exact g
  · have := OrderedRing.mul_pos h1 (b := - t.val c) (by grind)
    grind
theorem part_nonneg {c : Nat → K} {d : Expr} {n : Nat} (h : 0 ≤ run c (Expr.num (n + 1 : Nat)) * run c d) : 0 ≤ run c d := by
  rw [number] at h
  by_cases g : 0 ≤ run c d
  · exact g
  · have := OrderedRing.mul_pos (cast_pos (K := K) (Nat.succ_pos n)) (b := - run c d) (by grind)
    grind

/-- A row keeps its large term above zero if it is strict, or if one of the
terms in positive numbers is there. -/
def Above (t : Tree) (s : Side) : Prop := 0 < t.val c ∨ 0 ≤ t.val c ∧ 0 < parts s

theorem mono_nonneg : (zs : List K) → All (fun z => 0 ≤ z) zs → (s : List Nat) → 0 ≤ mono zs s
  | [], _, s => by cases s <;> exact Std.le_of_lt OrderedRing.zero_lt_one
  | _ :: _, _, [] => Std.le_of_lt OrderedRing.zero_lt_one
  | z :: zs, h, e :: s => by
      have h1 : (n : Nat) → 0 ≤ z ^ n := fun n => by
        induction n with
        | zero => rw [Semiring.pow_zero]; exact Std.le_of_lt OrderedRing.zero_lt_one
        | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih h.1
      exact OrderedRing.mul_nonneg (h1 e) (mono_nonneg zs h.2 s)
theorem sum_nonneg (zs : List K) (h : All (fun z => 0 ≤ z) zs) : (s : Side) → 0 ≤ sum zs s
  | [] => Std.le_refl _
  | t :: s => by
      have h1 := OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg (R := K) (a := t.2.1)) (mono_nonneg zs h t.2.2)
      have h2 := sum_nonneg zs h s
      show 0 ≤ ((t.2.1 : Nat) : K) * mono zs t.2.2 + sum zs s
      grind
theorem weaker : (zs : List K) → All (fun z => 0 < z) zs → All (fun z => 0 ≤ z) zs
  | [], _ => trivial
  | _ :: zs, h => ⟨Std.le_of_lt h.1, weaker zs h.2⟩
theorem sum_pos (zs : List K) (h : All (fun z => 0 < z) zs) : (s : Side) → 0 < parts s → 0 < sum zs s
  | [], g => by simp [parts] at g
  | (_, 0, e) :: s, g => by
      have h1 := sum_pos zs h s (by simpa [parts] using g)
      show 0 < ((0 : Nat) : K) * mono zs e + sum zs s
      rw [Semiring.natCast_zero]; grind
  | (_, n + 1, e) :: s, _ => by
      have h1 := OrderedRing.mul_pos (cast_pos (K := K) (Nat.succ_pos n)) (mono_pos zs h e)
      have h2 := sum_nonneg zs (weaker zs h) s
      show 0 < ((n + 1 : Nat) : K) * mono zs e + sum zs s
      grind

/-- What a row says about its large term. The unknowns of the first list are
above zero, those of the second not below. -/
theorem first (vs us : List Nat) (t : Tree) (B : Nat) (d : Expr) (s r : Side)
    (h : equal B (.add (.add t.whole (all vs s)) (all us r)) d = true)
    (pos : All (fun z => 0 < z) (among c vs)) (low : All (fun z => 0 ≤ z) (among c us)) :
    (0 ≤ t.val c → 0 ≤ run c d) ∧ (Above c t s → 0 < run c d) := by
  have h1 : run c t.whole + run c (all vs s) + run c (all us r) = run c d := equal_eq c h
  have h2 := sum_nonneg _ (weaker _ pos) s
  have h3 := sum_nonneg _ low r
  rw [all_eq, all_eq] at h1
  constructor
  · intro g
    have := whole_nonneg g
    grind
  · rintro (g | ⟨g, k⟩)
    · have h4 := OrderedRing.mul_pos (cast_pos (K := K) t.by_pos) g
      rw [t.clear c] at h1
      grind
    · have h4 := sum_pos _ pos s k
      have := whole_nonneg g
      grind

/-- An odd power is above zero only if its base is. -/
theorem gains (vs us : List Nat) (t : Tree) (B m v k : Nat) (big : List Nat) (s r : Side)
    (h : equal B (.add (.add t.whole (all vs s)) (all us r)) (.mul (term m vs big) (.pow (.var v) (2 * k + 1))) = true)
    (pos : All (fun z => 0 < z) (among c vs)) (low : All (fun z => 0 ≤ z) (among c us)) (g : Above c t s) :
    0 < c v := by
  have h1 : 0 < run c (term m vs big) * c v ^ (2 * k + 1) := (first c vs us t B _ s r h pos low).2 g
  rw [term_eq, Semiring.pow_succ, pow_twice] at h1
  by_cases h2 : 0 < c v
  · exact h2
  · have h3 := OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg (R := K) (a := m)) (Std.le_of_lt (mono_pos _ pos big))
    have h4 := OrderedRing.sq_nonneg (a := c v ^ k)
    have h5 : (c v ^ 2) ^ k = (c v ^ k) ^ 2 := by rw [← pow_twice, Nat.mul_comm, pow_twice]
    have h6 := OrderedRing.mul_nonneg h3 (OrderedRing.mul_nonneg h4 (b := - c v) (by grind))
    exfalso
    rw [h5] at h1
    grind

/-- The base is not below zero if the product is not. -/
theorem floor (vs us : List Nat) (t : Tree) (B m v : Nat) (big : List Nat) (s r : Side)
    (h : equal B (.add (.add t.whole (all vs s)) (all us r)) (.mul (term (m + 1) vs big) (.pow (.var v) 1)) = true)
    (pos : All (fun z => 0 < z) (among c vs)) (low : All (fun z => 0 ≤ z) (among c us)) (g : 0 ≤ t.val c) :
    0 ≤ c v := by
  have h1 : 0 ≤ run c (term (m + 1) vs big) * c v ^ 1 := (first c vs us t B _ s r h pos low).1 g
  rw [term_eq] at h1
  by_cases h2 : 0 ≤ c v
  · exact h2
  · have h3 := OrderedRing.mul_pos (OrderedRing.mul_pos (cast_pos (K := K) (Nat.succ_pos m)) (mono_pos _ pos big))
      (b := - c v) (by grind)
    grind

/-- No factor of a product above zero is zero. -/
theorem leaves (vs us : List Nat) (t : Tree) (B m v k : Nat) (big : List Nat) (s r : Side)
    (h : equal B (.add (.add t.whole (all vs s)) (all us r)) (.mul (term m us big) (.pow (.var v) (k + 1))) = true)
    (pos : All (fun z => 0 < z) (among c vs)) (low : All (fun z => 0 ≤ z) (among c us)) (g : Above c t s)
    (e : 0 ≤ c v) : 0 < c v := by
  have h1 : 0 < run c (term m us big) * c v ^ (k + 1) := (first c vs us t B _ s r h pos low).2 g
  rw [Semiring.pow_succ] at h1
  by_cases h2 : 0 < c v
  · exact h2
  · have h3 : c v = 0 := by grind
    exfalso
    rw [h3] at h1
    grind

theorem keep {c : Nat → K} {t : Tree} (h : t.val c = 0) : 0 ≤ t.val c := by grind
theorem flip {c : Nat → K} {t : Tree} (h : t.val c = 0) : 0 ≤ (Tree.sub (.num 0) t).val c := by
  have h1 : (Tree.num 0).val c = (0 : K) := run_zero c
  show 0 ≤ (Tree.num 0).val c - t.val c
  grind

/-- A row of the question as one large term and the others. -/
theorem side (vs : List Nat) (t : Tree) (B w o : Nat) (big : List Nat) (s : Side)
    (h : equal B (.add t.whole (all vs s)) (term o vs big) = true) (g : 0 ≤ t.val c) : Holds (among c vs) (w, o, big, s) := by
  have h1 : run c t.whole + run c (all vs s) = run c (term o vs big) := equal_eq c h
  have h2 := whole_nonneg g
  rw [all_eq, term_eq] at h1
  show sum (among c vs) s ≤ ((o : Nat) : K) * mono (among c vs) big
  grind

/-- A number without a divisor has the power q, and the power n of it is b / a. -/
def meets (r : Tree) (e q n a b : Nat) : Bool := decide (r.by = 1 ∧ 0 < n ∧ e * (n / e) = n ∧ q ^ (n / e) * a = b)

theorem meets_eq {r : Tree} {e q n a b : Nat} (h : meets r e q n a b = true) (w : (Tree.pow r e).val c = (Tree.num q).val c) :
    run c r.whole = r.val c ∧ 0 < ((n : Nat) : K) ∧ r.val c ^ n * ((a : Nat) : K) = ((b : Nat) : K) := by
  simp only [meets, decide_eq_true_eq] at h
  have h1 : r.val c ^ e = ((q : Nat) : K) := Eq.trans w (number c q)
  refine ⟨?_, cast_pos h.2.1, ?_⟩
  · rw [r.clear c, h.1, Semiring.natCast_one, Semiring.one_mul]
  · rw [← h.2.2.1, pow_twice, h1, ← Semiring.natCast_pow, ← Semiring.natCast_mul, h.2.2.2]

/-- The terms of the objective add up to at least the number r. -/
theorem fewest (vs : List Nat) (d r : Tree) (B n e q : Nat) (aim : Side) (rows : Rows)
    (h : equal B (.add (.mul (.num (n + 1 : Nat)) d.whole) r.whole) (all vs aim) = true) (f : full rows = true)
    (b : even (over 1 [] aim ++ items rows) = true)
    (k : meets r e q (count aim) (lower (over 1 [] aim ++ items rows)) (count aim ^ count aim * upper (over 1 [] aim ++ items rows)) = true)
    (p : (Tree.num 0).val c < r.val c) (w : (Tree.pow r e).val c = (Tree.num q).val c)
    (pos : All (fun z => 0 < z) (among c vs)) (g : All (Holds (among c vs)) rows) : 0 ≤ d.val c := by
  have h1 : run c (Expr.num (n + 1 : Nat)) * run c d.whole + run c r.whole = run c (all vs aim) := equal_eq c h
  have ⟨h2, h3, h4⟩ := meets_eq c k w
  have h5 : 0 < r.val c := by have : (Tree.num 0).val c = (0 : K) := run_zero c; grind
  have h6 := worth_over (among c vs) 1 [] (mono_pos _ pos []) aim
  rw [mono_nil, Semiring.natCast_one] at h6
  rw [all_eq, h2] at h1
  have h7 := over_pos h3 h5
  have h8 : ((count aim : Nat) : K) / r.val c * r.val c = ((count aim : Nat) : K) := by grind
  have h9 := rest _ pos _ rows g f b h7 (by
    rw [amount_over]
    rw [Semiring.natCast_mul, Semiring.natCast_pow] at h4
    have h9 := CommSemiring.mul_pow (((count aim : Nat) : K) / r.val c) (r.val c) (count aim)
    have h10 := pow_pos h5 (count aim)
    rw [h8] at h9
    generalize (((count aim : Nat) : K) / r.val c) ^ count aim = x at *
    generalize r.val c ^ count aim = y at *
    generalize ((count aim : Nat) : K) ^ count aim = z at *
    grind)
  rw [amount_over] at h9
  have h10 : sum (among c vs) aim = worth (among c vs) (over 1 [] aim) := by grind
  refine val_nonneg (part_nonneg (n := n) ?_)
  rw [← h10] at h9
  generalize ((count aim : Nat) : K) / r.val c = x at *
  by_cases h11 : r.val c ≤ sum (among c vs) aim
  · grind
  · have := OrderedRing.mul_pos h7 (b := r.val c - sum (among c vs) aim) (by grind)
    grind

/-- One product is at most the number r. -/
theorem greatest (vs : List Nat) (d r : Tree) (B n e q a m : Nat) (big : List Nat) (rows : Rows)
    (h : equal B (.add (.mul (.num (n + 1 : Nat)) d.whole) (term (a + 1) vs big)) r.whole = true) (f : full rows = true)
    (b : even ((m, m, [], big) :: items rows) = true)
    (k : meets r e q m (upper ((m, m, [], big) :: items rows)) ((a + 1) ^ m * lower ((m, m, [], big) :: items rows)) = true)
    (p : (Tree.num 0).val c < r.val c) (w : (Tree.pow r e).val c = (Tree.num q).val c)
    (pos : All (fun z => 0 < z) (among c vs)) (g : All (Holds (among c vs)) rows) : 0 ≤ d.val c := by
  have h1 : run c (Expr.num (n + 1 : Nat)) * run c d.whole + run c (term (a + 1) vs big) = run c r.whole := equal_eq c h
  have ⟨h2, h3, h4⟩ := meets_eq c k w
  have h5 : 0 < r.val c := by have : (Tree.num 0).val c = (0 : K) := run_zero c; grind
  have h6 := mono_pos _ pos big
  rw [term_eq, h2] at h1
  have h7 := cast_pos (K := K) (Nat.succ_pos a)
  have h8 := over_pos h5 h7
  have h9 : r.val c / ((a + 1 : Nat) : K) * ((a + 1 : Nat) : K) = r.val c := by grind
  have h10 : ((m + 0 : Nat) : K) ≤ r.val c / ((a + 1 : Nat) : K) * (((m : Nat) : K) * (mono (among c vs) [] / mono (among c vs) big) + 0) :=
    rest _ pos [(m, m, [], big)] rows g f b h8 (by
      show (r.val c / ((a + 1 : Nat) : K)) ^ m * _ = _
      rw [Semiring.natCast_mul, Semiring.natCast_pow] at h4
      have h10 := CommSemiring.mul_pow (r.val c / ((a + 1 : Nat) : K)) ((a + 1 : Nat) : K) m
      have h11 := pow_pos h7 m
      rw [h9] at h10
      show (r.val c / ((a + 1 : Nat) : K)) ^ m * ((upper ((m, m, [], big) :: items rows) : Nat) : K) = ((lower ((m, m, [], big) :: items rows) : Nat) : K)
      generalize (r.val c / ((a + 1 : Nat) : K)) ^ m = x at *
      generalize r.val c ^ m = y at *
      generalize ((a + 1 : Nat) : K) ^ m = z at *
      grind)
  rw [mono_nil, Nat.add_zero] at h10
  refine val_nonneg (part_nonneg (n := n) ?_)
  have h11 : ((m : Nat) : K) * mono (among c vs) big ≤ r.val c / ((a + 1 : Nat) : K) * ((m : Nat) : K) := by
    have h12 := OrderedRing.mul_nonneg (a := r.val c / ((a + 1 : Nat) : K) * (((m : Nat) : K) * (1 / mono (among c vs) big) + 0) - ((m : Nat) : K)) (by grind) (Std.le_of_lt h6)
    have h13 : 1 / mono (among c vs) big * mono (among c vs) big = 1 := by grind
    generalize r.val c / ((a + 1 : Nat) : K) = x at *
    generalize 1 / mono (among c vs) big = y at *
    generalize ((m : Nat) : K) = z at *
    generalize mono (among c vs) big = u at *
    have h14 : (x * (z * y + 0) - z) * u = x * z * (y * u) - z * u := by grind
    rw [h13] at h14
    grind
  generalize r.val c / ((a + 1 : Nat) : K) = x at *
  generalize ((a + 1 : Nat) : K) = y at *
  generalize ((m : Nat) : K) = z at *
  generalize mono (among c vs) big = u at *
  have h12 : u ≤ x := by
    by_cases h12 : u ≤ x
    · exact h12
    · have := OrderedRing.mul_pos h3 (b := u - x) (by grind)
      grind
  have h13 := OrderedRing.mul_nonneg (Std.le_of_lt h7) (b := x - u) (by grind)
  grind
end
end
end Nietslov.Powers
