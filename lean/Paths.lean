/-! Points, and pairs of them that choices pick. Of the pairs picked so far it
only matters which points they join, and of a point no longer than some open
pair may touch it. `linked` proves that a table may keep just that. -/
namespace Nietslov.Table

/-- Steps lead from one point to another. -/
inductive Way (E : Nat → Nat → Prop) : Nat → Nat → Prop
  | here (a : Nat) : Way E a a
  | step {a b c : Nat} : E a b → Way E b c → Way E a c

namespace Way
variable {E F : Nat → Nat → Prop} {a b c e : Nat}

theorem one (h : E a b) : Way E a b := .step h (.here b)

theorem trans (h : Way E a b) : Way E b c → Way E a c := by
  induction h with
  | here => exact id
  | step e _ ih => exact fun h => .step e (ih h)

/-- Each step may be a way itself. -/
theorem lift (h : ∀ a b, E a b → Way F a b) (w : Way E a b) : Way F a b := by
  induction w with
  | here => exact .here _
  | step e _ ih => exact (h _ _ e).trans ih

theorem back (h : ∀ a b, E a b → E b a) (w : Way E a b) : Way E b a := by
  induction w with
  | here => exact .here _
  | step e _ ih => exact ih.trans (one (h _ _ e))

/-- A way needs no pair twice. -/
theorem once {d : Bool} (w : Way (fun x y => E x y ∨ (x = a ∧ y = b) ∨ (d = false ∧ x = b ∧ y = a)) c e) :
    Way E c e ∨ (Way E c a ∧ Way E b e) ∨ (d = false ∧ Way E c b ∧ Way E a e) := by
  induction w with
  | here => exact .inl (.here _)
  | step h _ ih =>
    have here := @Way.here E
    have step := @Way.step E
    grind

theorem stuck (h : ∀ c, E a c → c = a) (w : Way E a b) : b = a := by
  induction w with
  | here => rfl
  | step e _ ih => cases h _ e; exact ih h

end Way

/-- Does one of the pairs lead from a to b? Without a direction it leads back too. -/
def Leads (directed : Bool) (pairs : List (Nat × Nat)) (a b : Nat) : Prop :=
  (a, b) ∈ pairs ∨ (directed = false ∧ (b, a) ∈ pairs)

/-- The pairs lead from each of these points to every other one. -/
def Joined (directed : Bool) (needed : List Nat) (pairs : List (Nat × Nat)) : Prop :=
  ∀ a ∈ needed, ∀ b ∈ needed, Way (Leads directed pairs) a b

/-- No pair leads from a to b while the others lead back from b to a. -/
def LoopFree (directed : Bool) (pairs : List (Nat × Nat)) : Prop :=
  ∀ a b others, pairs.Perm ((a, b) :: others) → ¬Way (Leads directed others) b a

/-- The pairs whose condition holds. -/
def chosen : List (Nat × Nat × Bool) → List (Nat × Nat)
  | [] => []
  | (a, b, c) :: l => cond c ((a, b) :: chosen l) (chosen l)

/-- The set of these numbers, one digit for each. -/
def bits : List Nat → Nat
  | [] => 0
  | p :: l => Nat.lor (Nat.shiftLeft 1 p) (bits l)

theorem testBit_bits (l : List Nat) (i : Nat) : (bits l).testBit i = decide (i ∈ l) := by
  induction l with
  | nil => simp [bits]
  | cons p l ih =>
    show (1 <<< p ||| bits l).testBit i = _
    rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, ih]
    simp [eq_comm]

theorem bits_lt {l : List Nat} {w : Nat} (h : ∀ p ∈ l, p < w) : bits l < 2 ^ w :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [testBit_bits, decide_eq_false_iff_not]; exact fun m => Nat.not_lt.mpr hi (h i m)

/-- Points in rows of w. -/
theorem place {w a b c d : Nat} (hb : b < w) (hd : d < w) : a * w + b = c * w + d ↔ a = c ∧ b = d := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩
  have e : ∀ {x y : Nat}, y < w → (x * w + y) / w = x := fun {x y} hy => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hy), Nat.div_eq_of_lt hy, Nat.zero_add]
  have : a = c := (e hb).symm.trans ((congrArg (· / w) h).trans (e hd))
  subst this; exact ⟨rfl, Nat.add_left_cancel h⟩

/-- One digit at the start of some rows times one row puts it into these rows. -/
theorem testBit_rows {w r : Nat} (hr : r < 2 ^ w) : ∀ (x c : Nat),
    (∀ x y, y < w → y ≠ 0 → c.testBit (x * w + y) = false) → ∀ y, y < w →
      (c * r).testBit (x * w + y) = (c.testBit (x * w) && r.testBit y) := by
  have cut : ∀ c : Nat, 0 < w → (∀ x y, y < w → y ≠ 0 → c.testBit (x * w + y) = false) → ∀ i,
      (c * r).testBit i = if i < w then c.testBit 0 && r.testBit i else (c / 2 ^ w * r).testBit (i - w) := by
    intro c hw hc i
    have first : c % 2 ^ w = cond (c.testBit 0) 1 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have one : (1 : Nat).testBit i = decide (0 = i) := Nat.testBit_two_pow (n := 0)
      rw [Nat.testBit_mod_two_pow]
      by_cases h0 : i = 0
      · subst h0; cases c.testBit 0 <;> simp [hw]
      · have : (decide (i < w) && c.testBit i) = false := by
          by_cases hi : i < w
          · have := hc 0 i hi h0; simp only [Nat.zero_mul, Nat.zero_add] at this; simp [this]
          · simp [hi]
        rw [this]; cases c.testBit 0 <;> simp [one, Ne.symm h0]
    have low : c % 2 ^ w * r < 2 ^ w := by
      rw [first]; cases c.testBit 0
      · simpa using Nat.two_pow_pos w
      · simpa using hr
    have split : c * r = 2 ^ w * (c / 2 ^ w * r) + c % 2 ^ w * r := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.div_add_mod]
    rw [split, Nat.testBit_two_pow_mul_add _ low, first]
    cases c.testBit 0 <;> simp
  intro x
  induction x with
  | zero => intro c hc y hy; rw [cut c (by omega) hc]; simp [hy]
  | succ x ih =>
    intro c hc y hy
    have at_ : ∀ i, (c / 2 ^ w).testBit i = c.testBit (i + w) := fun i => Nat.testBit_div_two_pow ..
    have e : ∀ x y, (x + 1) * w + y = x * w + y + w := fun x y => by rw [Nat.succ_mul]; omega
    have far : ¬x * w + y + w < w := by omega
    rw [e, cut c (by omega) hc, ite_eq_right far, Nat.add_sub_cancel,
      ih _ (fun x y hy h0 => by rw [at_, ← e]; exact hc _ _ hy h0) y hy, at_, Nat.succ_mul]

/-- Every one of the points l leads to every one. -/
def whole (w : Nat) (l : List Nat) : Nat := Nat.mul (bits (l.map (Nat.mul · w))) (bits l)

/-- A digit of R for each pair of points: does a lead to b? -/
def On (w R a b : Nat) : Prop := a < w ∧ b < w ∧ R.testBit (a * w + b) = true

theorem starts {w : Nat} {l : List Nat} {x y : Nat} (hy : y < w) :
    (bits (l.map (Nat.mul · w))).testBit (x * w + y) = decide (x ∈ l ∧ y = 0) := by
  rw [testBit_bits, decide_eq_decide, List.mem_map]
  refine ⟨fun ⟨z, hz, e⟩ => ?_, fun ⟨h, e⟩ => ⟨x, h, by rw [e]; rfl⟩⟩
  have := (place (d := y) (by omega) hy).mp (show z * w + 0 = x * w + y from e)
  exact ⟨this.1 ▸ hz, this.2.symm⟩

theorem on_whole {w : Nat} {l : List Nat} (h : ∀ p ∈ l, p < w) (a b : Nat) :
    On w (whole w l) a b ↔ a ∈ l ∧ b ∈ l := by
  have at_ : ∀ {b}, b < w → (whole w l).testBit (a * w + b) = decide (a ∈ l ∧ b ∈ l) := fun {b} hb => by
    have := testBit_rows (bits_lt h) a (bits (l.map (Nat.mul · w))) (fun x y hy h0 => by rw [starts hy]; simp [h0]) b hb
    refine this.trans ?_
    rw [show a * w = a * w + 0 from rfl, starts (by omega), testBit_bits]; simp
  exact ⟨fun ⟨_, hb, e⟩ => by simpa [at_ hb] using e, fun e => ⟨h _ e.1, h _ e.2, by simp [at_ (h _ e.2), e]⟩⟩

/-- Whoever leads to a now also leads to wherever b leads. -/
def onto (w u f a b R : Nat) : Nat :=
  Nat.lor R (Nat.mul (Nat.land (Nat.shiftRight R a) u) (Nat.land (Nat.shiftRight R (Nat.mul b w)) f))

/-- A digit for each row, and a full row. -/
def firsts (w : Nat) : Nat := bits ((List.range w).map (Nat.mul · w))
def full (w : Nat) : Nat := bits (List.range w)

theorem on_onto {w a b : Nat} (ha : a < w) (hb : b < w) (R x y : Nat) :
    On w (onto w (firsts w) (full w) a b R) x y ↔ On w R x y ∨ (On w R x a ∧ On w R b y) := by
  by_cases hx : x < w <;> by_cases hy : y < w <;> simp only [On, hx, hy, ha, hb, true_and, false_and, and_false, or_false]
  have sparse : ∀ x y, y < w → y ≠ 0 → (R >>> a &&& firsts w).testBit (x * w + y) = false := fun x y hy h0 => by
    rw [Nat.testBit_and, firsts, starts hy]; simp [h0]
  have small : R >>> (b * w) &&& full w < 2 ^ w :=
    Nat.lt_of_le_of_lt Nat.and_le_right (bits_lt fun p hp => List.mem_range.mp hp)
  have : (onto w (firsts w) (full w) a b R).testBit (x * w + y) =
      (R.testBit (x * w + y) || (R.testBit (x * w + a) && R.testBit (b * w + y))) := by
    show (R ||| (R >>> a &&& firsts w) * (R >>> (b * w) &&& full w)).testBit (x * w + y) = _
    rw [Nat.testBit_or, testBit_rows small x _ sparse y hy, Nat.testBit_and, Nat.testBit_and,
      show x * w = x * w + 0 from rfl, firsts, starts (by omega), full, testBit_bits,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.add_comm a]
    simp [hx, hy]
  rw [this]; simp

/-- What is known of a picture of points: ways go on, and lead back without a direction. -/
structure Closed (d : Bool) (w R : Nat) : Prop where
  trans {a b c : Nat} : On w R a b → On w R b c → On w R a c
  ends {a b : Nat} : On w R a b → On w R a a ∧ On w R b b
  back {a b : Nat} : d = false → On w R a b → On w R b a

/-- Add a pair. -/
noncomputable def merge {α : Type} (d : Bool) (w u f a b R : Nat) (go : Nat → α) : α :=
  forceNat (onto w u f a b R) fun R => cond d (go R) (forceNat (onto w u f b a R) go)

theorem merge_spec {d : Bool} {w a b R : Nat} (c : Closed d w R) (ha : On w R a a) (hb : On w R b b) :
    ∃ R', (∀ {α : Type} (go : Nat → α), merge d w (firsts w) (full w) a b R go = go R') ∧ Closed d w R' ∧
      (∀ x y, On w R x y → On w R' x y) ∧ On w R' a b ∧ (d = false → On w R' b a) ∧
      ∀ x y, On w R' x y → On w R x y ∨ (On w R x a ∧ On w R b y) ∨ (d = false ∧ On w R x b ∧ On w R a y) := by
  have one := on_onto ha.1 hb.1 R
  cases d with
  | true =>
    refine ⟨_, fun go => by simp only [merge, forceNat_eq, Bool.cond_true], ⟨?_, ?_, nofun⟩,
      fun x y h => (one x y).mpr (.inl h), (one a b).mpr (.inr ⟨ha, hb⟩), nofun,
      fun x y h => ((one x y).mp h).imp id .inl⟩
    · intro x y z; simp only [one]; have := @c.trans; grind
    · intro x y; simp only [one]; have := @c.ends; grind
  | false =>
    have two := on_onto hb.1 ha.1 (onto w (firsts w) (full w) a b R)
    have back : ∀ {x y}, On w R x y ↔ On w R y x := ⟨c.back rfl, c.back rfl⟩
    have all : ∀ x y, On w (onto w (firsts w) (full w) b a (onto w (firsts w) (full w) a b R)) x y ↔
        On w R x y ∨ (On w R x a ∧ On w R b y) ∨ (On w R x b ∧ On w R a y) := fun x y => by
      simp only [two, one]; have := @c.trans; have := @c.ends; grind
    refine ⟨_, fun go => by simp only [merge, forceNat_eq, Bool.cond_false], ⟨?_, ?_, fun _ => ?_⟩,
      fun x y h => (all x y).mpr (.inl h), (all a b).mpr (.inr (.inl ⟨ha, hb⟩)),
      fun _ => (all b a).mpr (.inr (.inr ⟨hb, ha⟩)), fun x y h => by simpa using (all x y).mp h⟩
    · intro x y z; simp only [all]; have := @c.trans; grind
    · intro x y; simp only [all]; have := @c.ends; grind
    · simp only [all]; grind

/-- The picture and the pairs still to come lead from a to b. -/
def Near (d : Bool) (w R : Nat) (ps : List (Nat × Nat)) (a b : Nat) : Prop := On w R a b ∨ Leads d ps a b

/-- What is still asked of the pairs ps. Each point of N has to lead to every
other one, or no loop may arise. -/
def Asks (j d : Bool) (w R N : Nat) (ps : List (Nat × Nat)) : Prop :=
  match j with
  | true => ∀ a b, N.testBit a = true → N.testBit b = true → Way (Near d w R ps) a b
  | false => ∀ a b others, ps.Perm ((a, b) :: others) → ¬Way (Near d w R others) b a

section
variable {d : Bool} {w a b R R' N : Nat} {l r : List (Nat × Nat)}

theorem near_perm (h : l.Perm r) (x y : Nat) : Near d w R l x y ↔ Near d w R r x y := by
  simp only [Near, Leads, h.mem_iff]

theorem way_perm (h : l.Perm r) {x y : Nat} (way : Way (Near d w R l) x y) : Way (Near d w R r) x y :=
  way.lift fun x y e => .one ((near_perm h x y).mp e)

theorem asks_perm {j : Bool} (h : l.Perm r) : Asks j d w R N l ↔ Asks j d w R N r := by
  cases j with
  | true => exact ⟨fun f a b ha hb => way_perm h (f a b ha hb), fun f a b ha hb => way_perm h.symm (f a b ha hb)⟩
  | false => exact ⟨fun f a b o p => f a b o (h.trans p), fun f a b o p => f a b o (h.symm.trans p)⟩

theorem near_cons (q : Nat × Nat) (x y : Nat) : Near d w R (q :: l) x y ↔
    Near d w R l x y ∨ (x = q.1 ∧ y = q.2) ∨ (d = false ∧ x = q.2 ∧ y = q.1) := by
  simp only [Near, Leads, List.mem_cons, Prod.ext_iff]; grind

theorem near_back (c : Closed d w R) (h : d = false) (x y : Nat) : Near d w R l x y → Near d w R l y x := by
  subst h; exact Or.imp (c.back rfl) (by simp only [Leads, true_and]; exact Or.symm)

/-- R' is the picture R with the pair (a, b). -/
structure Merged (d : Bool) (w a b R R' : Nat) : Prop where
  up {x y : Nat} : On w R x y → On w R' x y
  ab : On w R' a b
  ba : d = false → On w R' b a
  down {x y : Nat} : On w R' x y →
    On w R x y ∨ (On w R x a ∧ On w R b y) ∨ (d = false ∧ On w R x b ∧ On w R a y)

theorem way_merged (m : Merged d w a b R R') {x y : Nat} :
    Way (Near d w R ((a, b) :: l)) x y ↔ Way (Near d w R' l) x y := by
  constructor <;> refine Way.lift fun x y h => ?_
  · rcases (near_cons _ _ _).mp h with h | ⟨rfl, rfl⟩ | ⟨hd, rfl, rfl⟩
    · exact .one (h.imp m.up id)
    · exact .one (.inl m.ab)
    · exact .one (.inl (m.ba hd))
  · have on : ∀ {x y}, On w R x y → Way (Near d w R ((a, b) :: l)) x y := fun h => .one (.inl h)
    rcases h with h | h
    · rcases m.down h with h | ⟨h, h'⟩ | ⟨hd, h, h'⟩
      · exact on h
      · exact (on h).trans (.step ((near_cons _ _ _).mpr (.inr (.inl ⟨rfl, rfl⟩))) (on h'))
      · exact (on h).trans (.step ((near_cons _ _ _).mpr (.inr (.inr ⟨hd, rfl, rfl⟩))) (on h'))
    · exact .one ((near_cons _ _ _).mpr (.inl (.inr h)))

/-- If no pair closes a loop once (a, b) is in the picture, then (a, b) closes none. -/
theorem no_way_back (c : Closed d w R) (m : Merged d w a b R R') (ha : On w R a a) (new : ¬On w R b a) :
    Asks false d w R' N l → ¬Way (Near d w R l) b a := by
  induction l with
  | nil =>
    intro _ h
    have : ∀ {x y}, Way (Near d w R []) x y → On w R y y → On w R x y := fun h => by
      induction h with
      | here => exact id
      | step e _ ih => exact fun h => c.trans (by simpa [Near, Leads] using e) (ih h)
    exact new (this h ha)
  | cons q l ih =>
    intro h way
    have none := ih fun x y o p => fun way => h x y (q :: o) ((p.cons q).trans (.swap _ _ _))
      (way.lift fun x y e => .one ((near_cons _ _ _).mpr (.inl e)))
    refine h q.1 q.2 l (.refl _) ?_
    have up : ∀ {x y}, Way (Near d w R l) x y → Way (Near d w R' l) x y :=
      Way.lift fun _ _ h => .one (h.imp m.up id)
    rcases (way.lift (F := fun x y => Near d w R l x y ∨ (x = q.1 ∧ y = q.2) ∨ (d = false ∧ x = q.2 ∧ y = q.1))
      fun x y h => .one ((near_cons q x y).mp h)).once with h | ⟨h, h'⟩ | ⟨hd, h, h'⟩
    · exact absurd h none
    · exact (up h').trans ((Way.one (.inl m.ab)).trans (up h))
    · have back := near_back c hd (l := l)
      exact (up (h.back back)).trans ((Way.one (.inl (m.ba hd))).trans (up (h'.back back)))

theorem joined_merged (m : Merged d w a b R R') :
    Asks true d w R N ((a, b) :: l) ↔ Asks true d w R' N l := by
  simp only [Asks, way_merged m]

theorem free_merged (c : Closed d w R) (m : Merged d w a b R R') (ha : On w R a a) :
    Asks false d w R N ((a, b) :: l) ↔ ¬On w R b a ∧ Asks false d w R' N l := by
  constructor
  · intro h
    exact ⟨fun e => h a b l (.refl _) (.one (.inl e)), fun x y o p way =>
      h x y ((a, b) :: o) ((p.cons _).trans (.swap _ _ _)) ((way_merged m).mpr way)⟩
  · intro ⟨new, h⟩ x y o p way
    by_cases e : (a, b) = (x, y)
    · cases e
      exact no_way_back c m ha new h (way_perm p.cons_inv.symm way)
    · have mem : (a, b) ∈ o := (List.mem_cons.mp (p.mem_iff.mp (.head _))).resolve_left e
      have q := List.perm_cons_erase mem
      exact h x y _ ((p.trans ((q.cons _).trans (.swap _ _ _))).cons_inv) ((way_merged m).mp (way_perm q way))

/-- No pair touches p any more, so ways through p can skip it. -/
structure Without (w p R R' : Nat) : Prop where
  on (x y : Nat) : On w R' x y ↔ On w R x y ∧ x ≠ p ∧ y ≠ p

theorem way_without {p : Nat} (c : Closed d w R) (m : Without w p R R') (off : ∀ q ∈ l, q.1 ≠ p ∧ q.2 ≠ p)
    {x y : Nat} (hx : x ≠ p) (hy : y ≠ p) : Way (Near d w R l) x y ↔ Way (Near d w R' l) x y := by
  have away : ∀ {x y}, Leads d l x y → x ≠ p ∧ y ≠ p := fun h => by
    rcases h with h | ⟨_, h⟩
    · exact off _ h
    · exact (off _ h).symm
  have thin : ∀ {x y}, Way (Near d w R l) x y → y ≠ p → (x ≠ p → Way (Near d w R' l) x y) ∧
      (x = p → ∀ z, z ≠ p → On w R z p → Way (Near d w R' l) z y) := fun way => by
    induction way with
    | here => exact fun hy => ⟨fun _ => .here _, fun h => absurd h hy⟩
    | @step a b _ e _ ih =>
      intro hy
      have ih := ih hy
      constructor
      · intro ha
        by_cases hb : b = p
        · subst hb
          rcases e with e | e
          · exact ih.2 rfl a ha e
          · exact absurd rfl (away e).2
        · exact .step (e.imp (fun e => (m.on a b).mpr ⟨e, ha, hb⟩) id) (ih.1 hb)
      · rintro rfl z hz e'
        rcases e with e | e
        · by_cases hb : b = a
          · subst hb; exact ih.2 rfl z hz e'
          · exact .step (.inl ((m.on z b).mpr ⟨c.trans e' e, hz, hb⟩)) (ih.1 hb)
        · exact absurd rfl (away e).1
  exact ⟨fun way => (thin way hy).1 hx, Way.lift fun x y h => .one (h.imp (fun h => ((m.on x y).mp h).1) id)⟩

theorem closed_without {p : Nat} (c : Closed d w R) (m : Without w p R R') : Closed d w R' where
  trans h h' := by
    rw [m.on] at h h' ⊢; exact ⟨c.trans h.1 h'.1, h.2.1, h'.2.2⟩
  ends h := by
    rw [m.on] at h; simp only [m.on]; exact ⟨⟨(c.ends h.1).1, h.2.1, h.2.1⟩, (c.ends h.1).2, h.2.2, h.2.2⟩
  back hd h := by
    rw [m.on] at h ⊢; exact ⟨c.back hd h.1, h.2.2, h.2.1⟩

theorem free_without {p : Nat} (c : Closed d w R) (m : Without w p R R') (off : ∀ q ∈ l, q.1 ≠ p ∧ q.2 ≠ p) :
    Asks false d w R N l ↔ Asks false d w R' N l := by
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun o => forall_congr' fun h => ?_
  have ends := off (a, b) (h.mem_iff.mpr (.head _))
  rw [way_without c m (fun q hq => off q (h.mem_iff.mpr (.tail _ hq))) ends.2 ends.1]

/-- A point that has to lead to others passes this on to those that lead to it and back. -/
theorem joined_without {p M : Nat} (c : Closed d w R) (m : Without w p R R') (off : ∀ q ∈ l, q.1 ≠ p ∧ q.2 ≠ p)
    (hp : N.testBit p = true) (hM : ∀ q, M.testBit q = true ↔ q ≠ p ∧ (N.testBit q = true ∨ (On w R p q ∧ On w R q p)))
    (some : ∃ q, q ≠ p ∧ On w R p q ∧ On w R q p) :
    Asks true d w R N l ↔ Asks true d w R' M l := by
  obtain ⟨q, hq, pq, qp⟩ := some
  constructor
  · intro h a b ha hb
    rw [hM] at ha hb
    refine (way_without c m off ha.1 hb.1).mp ?_
    have to_p : ∀ {a}, N.testBit a = true ∨ (On w R p a ∧ On w R a p) → Way (Near d w R l) a p ∧ Way (Near d w R l) p a :=
      fun h' => h'.elim (fun h' => ⟨h _ _ h' hp, h _ _ hp h'⟩) fun h' => ⟨.one (.inl h'.2), .one (.inl h'.1)⟩
    exact (to_p ha.2).1.trans (to_p hb.2).2
  · intro h a b ha hb
    have at_q : M.testBit q = true := (hM q).mpr ⟨hq, .inr ⟨pq, qp⟩⟩
    have old : ∀ {a b}, M.testBit a = true → M.testBit b = true → Way (Near d w R l) a b := fun ha hb =>
      (way_without c m off ((hM _).mp ha).1 ((hM _).mp hb).1).mpr (h _ _ ha hb)
    have in_ : ∀ {a}, N.testBit a = true → a ≠ p → M.testBit a = true := fun ha hp => (hM _).mpr ⟨hp, .inl ha⟩
    by_cases ea : a = p <;> by_cases eb : b = p
    · subst ea eb; exact .here _
    · subst ea; exact .step (.inl pq) (old at_q (in_ hb eb))
    · subst eb; exact (old (in_ ha ea) at_q).trans (.one (.inl qp))
    · exact old (in_ ha ea) (in_ hb eb)

theorem joined_none {p : Nat} (stuck : ∀ q, On w R p q → q = p) (off : ∀ q ∈ l, q.1 ≠ p ∧ q.2 ≠ p)
    (hp : N.testBit p = true) {b : Nat} (hb : N.testBit b = true) (new : b ≠ p) : ¬Asks true d w R N l := by
  intro h
  refine new (Way.stuck (fun q e => ?_) (h p b hp hb))
  rcases e with e | e | ⟨_, e⟩
  · exact stuck q e
  · exact absurd rfl (off _ e).1
  · exact absurd rfl (off _ e).2

end

/-- A pair with the number zero is not picked. -/
noncomputable def off (z : Int) : Bool :=
  @Int.rec (fun _ => Bool) (fun n => Nat.beq n 0) (fun _ => false) z

/-- The pairs that are picked. -/
noncomputable def picks (x : Point) : List (Nat × Nat × Term) → List (Nat × Nat)
  | [] => []
  | (a, b, t) :: ps => cond (off (t.eval x)) (picks x ps) ((a, b) :: picks x ps)

/-- Add a pair if it is picked. Without `j`, stop if it closes a loop. -/
noncomputable def tie {α : Type} (stop : α) (j d : Bool) (w u f a b : Nat) (z : Int) (R : Nat)
    (go : Nat → α) : α :=
  cond (off z) (go R) <|
    cond (cond j false (taken R (Nat.add (Nat.mul b w) a))) stop (merge d w u f a b R go)

/-- Put a choice into an expression, if it is about that choice. -/
noncomputable abbrev Term.turn {α : Type} (i : Nat) (v : Int) (t : Term) (k : Term → α) : α :=
  match t.has i with
  | false => k t
  | true => (t.choose i v).hold k

theorem Term.turn_spec (i : Nat) (v : Int) (t : Term) : ∃ t' : Term,
    (∀ {α : Type} (k : Term → α), t.turn i v k = k t') ∧ ∀ x, t.eval (set x i v) = t'.eval x := by
  cases h : t.has i with
  | false => exact ⟨t, fun k => by simp only [turn, h], fun x => eval_set h x v⟩
  | true => exact ⟨t.choose i v, fun k => by simp only [turn, h, hold_eq], fun x => (eval_choose x i v t).symm⟩

/-- Add the pairs that one choice decides, and keep the others. -/
noncomputable abbrev absorb {α : Type} (stop : α) (j d : Bool) (w i : Nat) (v : Int) :
    List (Nat × Nat × Term) → Nat → (Nat → List (Nat × Nat × Term) → α) → α
  | [], R, k => k R []
  | (a, b, t) :: ps, R, k => t.turn i v fun t =>
    match t.known with
    | some z => tie stop j d w (firsts w) (full w) a b z R fun R => absorb stop j d w i v ps R k
    | none => absorb stop j d w i v ps R fun R ps => k R ((a, b, t) :: ps)

theorem absorb_spec {α : Type} (stop : α) (j d : Bool) (w i : Nat) (v : Int) (ps : List (Nat × Nat × Term)) :
    ∀ R, Closed d w R → (∀ q ∈ ps, On w R q.1 q.1 ∧ On w R q.2.1 q.2.1) →
    ((∀ k, absorb stop j d w i v ps R k = stop) ∧ ∀ N x l, ¬Asks j d w R N (l ++ picks (set x i v) ps)) ∨
    ∃ R' ps', (∀ k, absorb stop j d w i v ps R k = k R' ps') ∧ Closed d w R' ∧
      (∀ x y, On w R x y → On w R' x y) ∧
      (∀ P : Nat → Nat → Prop, (∀ q ∈ ps, P q.1 q.2.1) → ∀ q ∈ ps', P q.1 q.2.1) ∧
      ∀ N x l, Asks j d w R N (l ++ picks (set x i v) ps) ↔ Asks j d w R' N (l ++ picks x ps') := by
  induction ps with
  | nil => intro R c _; exact .inr ⟨R, [], fun _ => rfl, c, fun _ _ => id, fun _ h => h, fun _ _ _ => .rfl⟩
  | cons q ps ih =>
    obtain ⟨a, b, t⟩ := q
    intro R c live
    have ⟨ha, hb⟩ := live _ (.head _)
    have live := fun q hq => live q (.tail _ hq)
    obtain ⟨t', turn, same⟩ := Term.turn_spec i v t
    cases hz : t'.known with
    | none =>
      have put : ∀ N x l, Asks j d w R N (l ++ picks (set x i v) ((a, b, t) :: ps)) ↔
          Asks j d w R N ((l ++ cond (off (t'.eval x)) [] [(a, b)]) ++ picks (set x i v) ps) := fun N x l => by
        rw [picks, same]; cases off (t'.eval x) <;> simp
      rcases ih R c live with ⟨hk, hx⟩ | ⟨R', ps', hk, c', up, all, hx⟩
      · exact .inl ⟨fun k => by simp only [absorb, turn, hz, hk], fun N x l => by rw [put]; exact hx N x _⟩
      · refine .inr ⟨R', (a, b, t') :: ps', fun k => by simp only [absorb, turn, hz, hk], c', up,
          fun P h q hq => ?_, fun N x l => ?_⟩
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact h (a, b, t) (.head _)
          · exact all P (fun q hq => h q (.tail _ hq)) q hq
        · rw [put, hx, picks]; cases off (t'.eval x) <;> simp
    | some z =>
      have value : ∀ x, t.eval (set x i v) = z := fun x => (same x).trans (Term.eval_known x hz)
      cases h0 : off z with
      | true =>
        have step : ∀ k, absorb stop j d w i v ((a, b, t) :: ps) R k = absorb stop j d w i v ps R k := fun k => by
          simp only [absorb, turn, hz, tie, h0, Bool.cond_true]
        have put : ∀ x, picks (set x i v) ((a, b, t) :: ps) = picks (set x i v) ps := fun x => by
          rw [picks, value, h0]; rfl
        rcases ih R c live with ⟨hk, hx⟩ | ⟨R', ps', hk, c', up, all, hx⟩
        · exact .inl ⟨fun k => by rw [step, hk], fun N x l => by rw [put]; exact hx N x l⟩
        · exact .inr ⟨R', ps', fun k => by rw [step, hk], c', up, fun P h => all P fun q hq => h q (.tail _ hq),
            fun N x l => by rw [put]; exact hx N x l⟩
      | false =>
        obtain ⟨R1, merge, c1, up, ab, ba, down⟩ := merge_spec c ha hb
        have m : Merged d w a b R R1 := ⟨up _ _, ab, ba, down _ _⟩
        have put : ∀ N x l, Asks j d w R N (l ++ picks (set x i v) ((a, b, t) :: ps)) ↔
            Asks j d w R N ((a, b) :: (l ++ picks (set x i v) ps)) := fun N x l => by
          rw [picks, value, h0]; exact asks_perm List.perm_middle
        have closes : taken R (Nat.add (Nat.mul b w) a) = true ↔ On w R b a := by
          rw [taken_eq]; exact ⟨fun h => ⟨hb.1, ha.1, h⟩, fun h => h.2.2⟩
        by_cases stops : j = false ∧ On w R b a
        · obtain ⟨rfl, back⟩ := stops
          exact .inl ⟨fun k => by simp only [absorb, turn, hz, tie, h0, Bool.cond_false, closes.mpr back, Bool.cond_true],
            fun N x l h => ((free_merged c m ha).mp ((put N x l).mp h)).1 back⟩
        · have step : ∀ k, absorb stop j d w i v ((a, b, t) :: ps) R k = absorb stop j d w i v ps R1 k := fun k => by
            have : cond j false (taken R (Nat.add (Nat.mul b w) a)) = false := by
              cases j with
              | true => rfl
              | false => exact Bool.eq_false_iff.mpr fun h => stops ⟨rfl, closes.mp h⟩
            simp only [absorb, turn, hz, tie, h0, Bool.cond_false, this, merge]
          have put : ∀ N x l, Asks j d w R N (l ++ picks (set x i v) ((a, b, t) :: ps)) ↔
              Asks j d w R1 N (l ++ picks (set x i v) ps) := fun N x l => by
            rw [put]
            cases j with
            | true => exact joined_merged m
            | false => exact (free_merged c m ha).trans (and_iff_right fun h => stops ⟨rfl, h⟩)
          rcases ih R1 c1 (fun q hq => (live q hq).imp (up _ _) (up _ _)) with ⟨hk, hx⟩ | ⟨R', ps', hk, c', up', all, hx⟩
          · exact .inl ⟨fun k => by rw [step, hk], fun N x l => by rw [put]; exact hx N x l⟩
          · exact .inr ⟨R', ps', fun k => by rw [step, hk], c', fun x y h => up' x y (up x y h),
              fun P h => all P fun q hq => h q (.tail _ hq), fun N x l => by rw [put]; exact hx N x l⟩

/-- Every point but p. -/
def others (w p : Nat) : List Nat := (List.range w).filter (· != p)

theorem mem_others {w p q : Nat} : q ∈ others w p ↔ q < w ∧ q ≠ p := by simp [others]

/-- The points that lead to p. -/
noncomputable def into (w p R : Nat) : Nat → Nat :=
  @Nat.rec (fun _ => Nat) 0 fun q s =>
    cond (taken R (Nat.add (Nat.mul q w) p)) (Nat.lor s (Nat.shiftLeft 1 q)) s

theorem testBit_into (w p R n q : Nat) :
    (into w p R n).testBit q = (decide (q < n) && R.testBit (q * w + p)) := by
  induction n with
  | zero => exact (Nat.zero_testBit q).trans (by simp)
  | succ n ih =>
    show (cond (taken R (n * w + p)) (into w p R n ||| 1 <<< n) (into w p R n)).testBit q = _
    rw [taken_eq]
    by_cases h : q = n
    · subst h; cases e : R.testBit (q * w + p) <;> simp [ih, Nat.one_shiftLeft]
    · have : (q < n + 1) = (q < n) := propext (by omega)
      cases R.testBit (n * w + p) <;> simp [ih, Nat.one_shiftLeft, Ne.symm h, this]

noncomputable def clear {α : Type} (m R : Nat) (go : Nat → α) : α := forceNat (Nat.land R m) go

/-- No open pair touches p. If it still has to lead to others, then those that
it leads to and back take this over. Without any it can lead nowhere. -/
noncomputable def leave {α : Type} (stop : α) (d : Bool) (w g m o p R N : Nat) (go : Nat → Nat → α) : α :=
  cond (taken N p)
    (forceNat (Nat.land N g) fun M =>
      forceNat (Nat.land (Nat.shiftRight R (Nat.mul p w)) g) fun A =>
      forceNat (cond d (Nat.land A (into w p R w)) A) fun B =>
      cond (Nat.beq (Nat.land M B) M) (go o 0) <|
      cond (Nat.beq B 0) (cond (Nat.beq A 0) stop (go R N)) <|
      clear m R fun R => forceNat (Nat.lor M B) fun N => go R N)
    (clear m R fun R => go R N)

theorem without_clear {w p R : Nat} :
    Without w p R (Nat.land R (whole w (others w p))) where
  on x y := by
    have := on_whole (w := w) (l := others w p) (fun q hq => (mem_others.mp hq).1) x y
    show On w (R &&& whole w (others w p)) x y ↔ _
    simp only [On, Nat.testBit_and, Bool.and_eq_true, mem_others] at this ⊢
    grind

theorem closed_whole {d : Bool} {w : Nat} {l : List Nat} (h : ∀ q ∈ l, q < w) : Closed d w (whole w l) := by
  constructor <;> simp only [on_whole h] <;> grind

theorem some_digit {n : Nat} (h : n ≠ 0) : ∃ i, n.testBit i = true :=
  Classical.byContradiction fun none => h <| Nat.eq_of_testBit_eq fun i => by
    rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr fun hi => none ⟨i, hi⟩

theorem leave_spec {α : Type} (stop : α) {d : Bool} {w p R N : Nat} {stay : List Nat} (c : Closed d w R)
    (hN : ∀ q, N.testBit q = true → On w R q q) (small : ∀ q ∈ stay, q < w) (hp : p ∉ stay) :
    ((∀ k, leave stop d w (bits (others w p)) (whole w (others w p)) (whole w stay) p R N k = stop) ∧
      ∀ l, (∀ q ∈ l, q.1 ≠ p ∧ q.2 ≠ p) → ¬Asks true d w R N l) ∨
    ∃ R' N', (∀ k, leave stop d w (bits (others w p)) (whole w (others w p)) (whole w stay) p R N k = k R' N') ∧
      Closed d w R' ∧ (∀ q, N'.testBit q = true → On w R' q q) ∧ (∀ q ∈ stay, On w R q q → On w R' q q) ∧
      ∀ l, (∀ q ∈ l, q.1 ≠ p ∧ q.2 ≠ p) → (Asks true d w R N l ↔ Asks true d w R' N' l) := by
  have m := @without_clear w p R
  have rest : ∀ q ∈ stay, On w R q q → On w (Nat.land R (whole w (others w p))) q q := fun q hq h =>
    (m.on q q).mpr ⟨h, fun e => hp (e ▸ hq), fun e => hp (e ▸ hq)⟩
  cases hn : N.testBit p with
  | false =>
    have ne : ∀ {q}, N.testBit q = true → q ≠ p := fun h e => by rw [e, hn] at h; cases h
    refine .inr ⟨_, N, fun k => by simp only [leave, taken_eq, hn, Bool.cond_false, clear, forceNat_eq],
      closed_without c m, fun q hq => (m.on q q).mpr ⟨hN q hq, ne hq, ne hq⟩, rest, fun l far => ?_⟩
    exact forall_congr' fun a => forall_congr' fun b => forall_congr' fun ha => forall_congr' fun hb =>
      way_without c m far (ne ha) (ne hb)
  | true =>
    have pp := hN p hn
    generalize hM : Nat.land N (bits (others w p)) = M
    generalize hA : Nat.land (Nat.shiftRight R (Nat.mul p w)) (bits (others w p)) = A
    generalize hB : cond d (Nat.land A (into w p R w)) A = B
    have inM : ∀ q, M.testBit q = true ↔ N.testBit q = true ∧ q ≠ p := fun q => by
      rw [← hM]; show (N &&& _).testBit q = true ↔ _
      rw [Nat.testBit_and, testBit_bits]; simp only [Bool.and_eq_true, decide_eq_true_eq, mem_others]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hN q h.1).1, h.2⟩⟩
    have inA : ∀ q, A.testBit q = true ↔ On w R p q ∧ q ≠ p := fun q => by
      rw [← hA]; show (R >>> (p * w) &&& _).testBit q = true ↔ _
      rw [Nat.testBit_and, testBit_bits, Nat.testBit_shiftRight]
      simp only [Bool.and_eq_true, decide_eq_true_eq, mem_others, On, pp.1, true_and]; grind
    have inB : ∀ q, B.testBit q = true ↔ (On w R p q ∧ On w R q p) ∧ q ≠ p := fun q => by
      rw [← hB]
      cases d with
      | false => rw [Bool.cond_false, inA]; have := @c.back p q rfl; grind
      | true =>
        show (A &&& _).testBit q = true ↔ _
        rw [Nat.testBit_and, Bool.and_eq_true, inA, testBit_into]
        simp only [Bool.and_eq_true, decide_eq_true_eq, On, pp.1, true_and]; grind
    have run : ∀ k, leave stop d w (bits (others w p)) (whole w (others w p)) (whole w stay) p R N k =
        cond (Nat.beq (Nat.land M B) M) (k (whole w stay) 0) (cond (Nat.beq B 0) (cond (Nat.beq A 0) stop (k R N))
          (k (Nat.land R (whole w (others w p))) (Nat.lor M B))) := fun k => by
      simp only [leave, taken_eq, hn, Bool.cond_true, clear, forceNat_eq, hM, hA, hB]
    simp only [run]
    cases h1 : Nat.beq (Nat.land M B) M with
    | true =>
      have sub : ∀ {q}, N.testBit q = true → Way (On w R) p q ∧ Way (On w R) q p := fun {q} hq => by
        by_cases e : q = p
        · subst e; exact ⟨.here _, .here _⟩
        · have h : (M &&& B).testBit q = true := by
            rw [show M &&& B = M from Nat.eq_of_beq_eq_true h1]; exact (inM q).mpr ⟨hq, e⟩
          rw [Nat.testBit_and, Bool.and_eq_true, inB] at h
          exact ⟨.one h.2.1.1, .one h.2.1.2⟩
      refine .inr ⟨_, 0, fun _ => rfl, closed_whole small, fun q h => by simp at h,
        fun q hq _ => (on_whole small q q).mpr ⟨hq, hq⟩, fun l _ => ⟨fun _ a b h => by simp at h, fun _ a b ha hb => ?_⟩⟩
      exact ((sub ha).2.trans (sub hb).1).lift fun _ _ h => .one (.inl h)
    | false =>
      have more : M ≠ 0 := fun h => by rw [h, show Nat.land 0 B = 0 from Nat.zero_and B] at h1; cases h1
      cases h2 : Nat.beq B 0 with
      | true =>
        have none := Nat.eq_of_beq_eq_true h2
        cases h3 : Nat.beq A 0 with
        | true =>
          have alone := Nat.eq_of_beq_eq_true h3
          obtain ⟨q, hq⟩ := some_digit more
          rw [inM] at hq
          refine .inl ⟨fun _ => rfl, fun l far => joined_none (fun q h => ?_) far hn hq.1 hq.2⟩
          refine Classical.byContradiction fun e => ?_
          have := (inA q).mpr ⟨h, e⟩
          rw [alone, Nat.zero_testBit] at this; cases this
        | false => exact .inr ⟨R, N, fun _ => rfl, c, hN, fun _ _ => id, fun _ _ => .rfl⟩
      | false =>
        obtain ⟨q, hq⟩ := some_digit (n := B) fun h => by subst h; cases h2
        rw [inB] at hq
        have inN : ∀ q, (Nat.lor M B).testBit q = true ↔ q ≠ p ∧ (N.testBit q = true ∨ (On w R p q ∧ On w R q p)) := fun q => by
          show (M ||| B).testBit q = true ↔ _
          rw [Nat.testBit_or, Bool.or_eq_true, inM, inB]; grind
        refine .inr ⟨_, _, fun _ => rfl, closed_without c m, fun q hq => ?_, rest, fun l far =>
          joined_without c m far hn inN ⟨q, hq.2, hq.1⟩⟩
        have h := (inN q).mp hq
        exact (m.on q q).mpr ⟨h.2.elim (hN q) fun h => (c.ends h.1).2, h.1, h.1⟩

/-- Let these points leave one by one. -/
noncomputable abbrev retire {α : Type} (stop : α) (j d : Bool) (w o : Nat) :
    List Nat → Nat → Nat → (Nat → Nat → α) → α
  | [], R, N, k => k R N
  | p :: ps, R, N, k =>
    match j with
    | true => leave stop d w (bits (others w p)) (whole w (others w p)) o p R N fun R N => retire stop j d w o ps R N k
    | false => clear (whole w (others w p)) R fun R => retire stop j d w o ps R N k

theorem retire_spec {α : Type} (stop : α) {j d : Bool} {w : Nat} {stay : List Nat} (small : ∀ q ∈ stay, q < w)
    (gone : List Nat) : ∀ {R N : Nat}, Closed d w R → (j = true → ∀ q, N.testBit q = true → On w R q q) →
    (∀ p ∈ gone, p ∉ stay) →
    ((∀ k, retire stop j d w (whole w stay) gone R N k = stop) ∧
      ∀ l, (∀ p ∈ gone, ∀ q ∈ l, q.1 ≠ p ∧ q.2 ≠ p) → ¬Asks j d w R N l) ∨
    ∃ R' N', (∀ k, retire stop j d w (whole w stay) gone R N k = k R' N') ∧
      Closed d w R' ∧ (j = true → ∀ q, N'.testBit q = true → On w R' q q) ∧ (∀ q ∈ stay, On w R q q → On w R' q q) ∧
      ∀ l, (∀ p ∈ gone, ∀ q ∈ l, q.1 ≠ p ∧ q.2 ≠ p) → (Asks j d w R N l ↔ Asks j d w R' N' l) := by
  induction gone with
  | nil => intro R N c hN _; exact .inr ⟨R, N, fun _ => rfl, c, hN, fun _ _ => id, fun _ _ => .rfl⟩
  | cons p ps ih =>
    intro R N c hN hp
    have ih := fun {R N : Nat} (c : Closed d w R) (hN : j = true → ∀ q, N.testBit q = true → On w R q q) =>
      ih c hN fun p h => hp p (.tail _ h)
    have one : ((∀ k, retire stop j d w (whole w stay) (p :: ps) R N k = stop) ∧
          ∀ l, (∀ q ∈ l, q.1 ≠ p ∧ q.2 ≠ p) → ¬Asks j d w R N l) ∨
        ∃ R' N', (∀ k, retire stop j d w (whole w stay) (p :: ps) R N k = retire stop j d w (whole w stay) ps R' N' k) ∧
          Closed d w R' ∧ (j = true → ∀ q, N'.testBit q = true → On w R' q q) ∧ (∀ q ∈ stay, On w R q q → On w R' q q) ∧
          ∀ l, (∀ q ∈ l, q.1 ≠ p ∧ q.2 ≠ p) → (Asks j d w R N l ↔ Asks j d w R' N' l) := by
      have hp := hp p (.head _)
      cases j with
      | true =>
        rcases leave_spec stop c (hN rfl) small hp with ⟨hk, hx⟩ | ⟨R', N', hk, c', hN', keep, hx⟩
        · exact .inl ⟨fun k => by rw [retire]; exact hk _, hx⟩
        · exact .inr ⟨R', N', fun k => by rw [retire]; exact hk _, c', fun _ => hN', keep, hx⟩
      | false =>
        have m := @without_clear w p R
        exact .inr ⟨_, N, fun k => by simp only [retire, clear, forceNat_eq], closed_without c m, nofun,
          fun q hq h => (m.on q q).mpr ⟨h, fun e => hp (e ▸ hq), fun e => hp (e ▸ hq)⟩, fun l far => free_without c m far⟩
    rcases one with ⟨hk, hx⟩ | ⟨R1, N1, hk, c1, hN1, keep, hx⟩
    · exact .inl ⟨hk, fun l far => hx l (far p (.head _))⟩
    · rcases ih c1 hN1 with ⟨hk', hx'⟩ | ⟨R', N', hk', c', hN', keep', hx'⟩
      · exact .inl ⟨fun k => (hk k).trans (hk' k), fun l far => by
          rw [hx l (far p (.head _))]; exact hx' l fun p h => far p (.tail _ h)⟩
      · exact .inr ⟨R', N', fun k => (hk k).trans (hk' k), c', hN', fun q hq h => keep' q hq (keep q hq h),
          fun l far => (hx l (far p (.head _))).trans (hx' l fun p h => far p (.tail _ h))⟩

/-- Does each point of N lead to every other one? -/
noncomputable def settled (w R N : Nat) : Nat → Bool :=
  @Nat.rec (fun _ => Bool) true fun p ok =>
    cond (taken N p) (cond (Nat.beq (Nat.land N (Nat.shiftRight R (Nat.mul p w))) N) ok false) ok

theorem settled_spec {d : Bool} {w R N : Nat} (c : Closed d w R) (hN : ∀ q, N.testBit q = true → On w R q q) :
    settled w R N w = true ↔ Asks true d w R N [] := by
  have way : ∀ {a b}, N.testBit a = true → (Way (Near d w R []) a b ↔ On w R a b) := fun {a b} ha =>
    ⟨fun h => by
      have : ∀ {x y}, Way (Near d w R []) x y → On w R x x → On w R x y := fun h => by
        induction h with
        | here => exact id
        | @step a b _ e _ ih =>
          have e : On w R a b := by simpa [Near, Leads] using e
          exact fun _ => c.trans e (ih (c.ends e).2)
      exact this h (hN a ha), fun h => .one (.inl h)⟩
  have each : ∀ n, settled w R N n = true ↔
      ∀ p, p < n → N.testBit p = true → ∀ q, N.testBit q = true → R.testBit (p * w + q) = true := fun n => by
    induction n with
    | zero => exact ⟨fun _ p h => absurd h (Nat.not_lt_zero p), fun _ => rfl⟩
    | succ n ih =>
      have row : Nat.beq (Nat.land N (Nat.shiftRight R (Nat.mul n w))) N = true ↔
          ∀ q, N.testBit q = true → R.testBit (n * w + q) = true := by
        rw [Nat.beq_eq]; show N &&& R >>> (n * w) = N ↔ _
        refine ⟨fun h q hq => ?_, fun h => Nat.eq_of_testBit_eq fun q => ?_⟩
        · rw [← h, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at hq; exact hq.2
        · rw [Nat.testBit_and, Nat.testBit_shiftRight]
          cases hq : N.testBit q with
          | false => simp only [Bool.false_and]
          | true => simp only [Bool.true_and, h q hq]
      show cond (taken N n) (cond (Nat.beq _ N) (settled w R N n) false) (settled w R N n) = true ↔ _
      rw [taken_eq]
      have split : ∀ P : Nat → Prop, (∀ p, p < n + 1 → P p) ↔ P n ∧ ∀ p, p < n → P p := fun P =>
        ⟨fun h => ⟨h n (by omega), fun p hp => h p (by omega)⟩, fun h p hp => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
          · exact h.2 p hp
          · exact h.1⟩
      rw [split, ← ih, ← row]
      cases N.testBit n <;> cases Nat.beq (Nat.land N (Nat.shiftRight R (Nat.mul n w))) N <;> simp
  rw [each]
  exact ⟨fun h a b ha hb => (way ha).mpr ⟨(hN a ha).1, (hN b hb).1, h a (hN a ha).1 ha b hb⟩,
    fun h p _ hp q hq => ((way hp).mp (h p q hp hq)).2.2⟩

/-- Go on if each point of N leads to every other one. -/
noncomputable def check {α : Type} (stop : α) (w R N : Nat) (go : α) : α := cond (settled w R N w) go stop

/-- One condition about points, and what the earlier choices leave of it. -/
structure Links where
  joined : Bool
  directed : Bool
  /-- The points are the numbers below this. -/
  width : Nat
  /-- The points that open pairs may touch. -/
  live : List Nat
  reach : Nat
  need : Nat
  pairs : List (Nat × Nat × Term)

/-- Is p a point of an open pair? -/
def touched : List (Nat × Nat × Term) → Nat → Bool
  | [], _ => false
  | (a, b, _) :: ps, p => cond (Nat.beq a p) true (cond (Nat.beq b p) true (touched ps p))

theorem touched_iff {ps : List (Nat × Nat × Term)} {p : Nat} :
    touched ps p = true ↔ ∃ e ∈ ps, e.1 = p ∨ e.2.1 = p := by
  induction ps with
  | nil => simp [touched]
  | cons q ps ih =>
    obtain ⟨a, b, t⟩ := q
    simp only [touched, Bool.cond_eq_ite, Nat.beq_eq, ite_eq_left_iff, List.mem_cons, exists_eq_or_imp, ← ih]
    grind

/-- Split a list. The kernel computes fast with numbers that stand next to no
variable, so the parts must not mention the test. -/
noncomputable abbrev part {α : Type} (f : Nat → Bool) : List Nat → (List Nat → List Nat → α) → α
  | [], k => k [] []
  | p :: l, k => match f p with
    | true => part f l fun stay gone => k (p :: stay) gone
    | false => part f l fun stay gone => k stay (p :: gone)

theorem part_eq {α : Type} (f : Nat → Bool) (l : List Nat) (k : List Nat → List Nat → α) :
    part f l k = k (l.filter f) (l.filter (!f ·)) := by
  induction l generalizing k with
  | nil => rfl
  | cons p l ih => rw [part]; cases h : f p <;> simp [h, ih]

noncomputable abbrev Links.step {α : Type} (stop : α) (i : Nat) (v : Int) : Links → (Option Links → α) → α
  | ⟨j, d, w, live, R, N, ps⟩, k => absorb stop j d w i v ps R fun R ps =>
    match ps with
    | [] => match j with
      | true => check stop w R N (k none)
      | false => k none
    | q :: qs => part (touched (q :: qs)) live fun stay gone =>
        retire stop j d w (whole w stay) gone R N fun R N => k (some ⟨j, d, w, stay, R, N, q :: qs⟩)

def Links.Holds (x : Point) (L : Links) : Prop := Asks L.joined L.directed L.width L.reach L.need (picks x L.pairs)

structure Links.Good (L : Links) : Prop where
  closed : Closed L.directed L.width L.reach
  small : ∀ p ∈ L.live, p < L.width
  ends : ∀ q ∈ L.pairs, (q.1 ∈ L.live ∧ On L.width L.reach q.1 q.1) ∧ q.2.1 ∈ L.live ∧ On L.width L.reach q.2.1 q.2.1
  need : L.joined = true → ∀ q, L.need.testBit q = true → On L.width L.reach q q

theorem picks_sub {x : Point} {ps : List (Nat × Nat × Term)} {q : Nat × Nat} (h : q ∈ picks x ps) :
    ∃ t, (q.1, q.2, t) ∈ ps := by
  induction ps with
  | nil => cases h
  | cons p ps ih =>
    obtain ⟨a, b, t⟩ := p
    simp only [picks] at h
    have old : q ∈ picks x ps → ∃ t', (q.1, q.2, t') ∈ (a, b, t) :: ps := fun h => (ih h).imp fun _ => .tail _
    cases h0 : off (t.eval x) with
    | true => rw [h0] at h; exact old h
    | false =>
      rw [h0] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨t, .head _⟩
      · exact old h

theorem Links.step_spec {α : Type} (stop : α) (i : Nat) (v : Int) (L : Links) (good : L.Good) :
    ((∀ k, L.step stop i v k = stop) ∧ ∀ x, ¬L.Holds (set x i v)) ∨
    ∃ o : Option Links, (∀ k, L.step stop i v k = k o) ∧ (∀ L' ∈ o, L'.Good) ∧
      ∀ x, L.Holds (set x i v) ↔ ∀ L' ∈ o, L'.Holds x := by
  rcases absorb_spec stop L.joined L.directed L.width i v L.pairs L.reach good.closed
    (fun q hq => ⟨(good.ends q hq).1.2, (good.ends q hq).2.2⟩) with ⟨hk, hx⟩ | ⟨R, ps, hk, c, up, all, hx⟩
  · exact .inl ⟨fun k => hk _, fun x => hx L.need x []⟩
  have need := fun hj q hq => up q q (good.need hj q hq)
  cases ps with
  | nil =>
    have run : ∀ k, L.step stop i v k = match L.joined with
      | true => check stop L.width R L.need (k none)
      | false => k none := fun k => hk _
    have last : L.joined = false → ∀ x, L.Holds (set x i v) := fun h x => by
      refine (hx L.need x []).mpr ?_
      rw [h]; exact fun a b o p => absurd p.length_eq (by simp [picks])
    cases hj : L.joined with
    | false =>
      exact .inr ⟨none, fun k => by rw [run, hj], nofun, fun x => ⟨nofun, fun _ => last hj x⟩⟩
    | true =>
      have ask := settled_spec c (need hj)
      have hx : ∀ x, L.Holds (set x i v) ↔ settled L.width R L.need L.width = true := fun x => by
        rw [ask, ← hj]; exact hx L.need x []
      cases h : settled L.width R L.need L.width with
      | false => exact .inl ⟨fun k => by rw [run, hj]; simp only [check, h, Bool.cond_false], fun x => by rw [hx, h]; nofun⟩
      | true =>
        exact .inr ⟨none, fun k => by rw [run, hj]; simp only [check, h, Bool.cond_true], nofun,
          fun x => ⟨nofun, fun _ => (hx x).mpr h⟩⟩
  | cons q qs =>
    have far : ∀ x, ∀ p ∈ L.live.filter (!touched (q :: qs) ·), ∀ e ∈ picks x (q :: qs), e.1 ≠ p ∧ e.2 ≠ p := by
      intro x p hp e he
      obtain ⟨t, ht⟩ := picks_sub he
      have := (List.mem_filter.mp hp).2
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, touched_iff] at this
      exact ⟨fun h => this ⟨_, ht, .inl h⟩, fun h => this ⟨_, ht, .inr h⟩⟩
    have ends := all (fun a b => (a ∈ L.live ∧ On L.width R a a) ∧ b ∈ L.live ∧ On L.width R b b) fun q hq =>
      ⟨(good.ends q hq).1.imp id (up _ _), (good.ends q hq).2.imp id (up _ _)⟩
    have small : ∀ p ∈ L.live.filter (touched (q :: qs)), p < L.width := fun p hp => good.small p (List.mem_filter.mp hp).1
    have apart : ∀ p ∈ L.live.filter (!touched (q :: qs) ·), p ∉ L.live.filter (touched (q :: qs)) := fun p hp hq => by
      have := (List.mem_filter.mp hp).2; rw [(List.mem_filter.mp hq).2] at this; cases this
    rcases retire_spec stop small _ c need apart with ⟨hk', hx'⟩ | ⟨R', N', hk', c', need', keep, hx'⟩
    · exact .inl ⟨fun k => (hk _).trans ((part_eq ..).trans (hk' _)), fun x h => hx' _ (far x) ((hx L.need x []).mp h)⟩
    · refine .inr ⟨some _, fun k => (hk _).trans ((part_eq ..).trans (hk' _)), fun L' h => ?_, fun x => ?_⟩
      · cases h
        refine ⟨c', small, fun e he => ?_, need'⟩
        have ⟨⟨a, on_a⟩, b, on_b⟩ := ends e he
        have in_ : ∀ {p}, p ∈ L.live → (e.1 = p ∨ e.2.1 = p) → p ∈ L.live.filter (touched (q :: qs)) := fun h h' =>
          List.mem_filter.mpr ⟨h, touched_iff.mpr ⟨e, he, h'⟩⟩
        exact ⟨⟨in_ a (.inl rfl), keep _ (in_ a (.inl rfl)) on_a⟩, in_ b (.inr rfl), keep _ (in_ b (.inr rfl)) on_b⟩
      · refine ((hx L.need x []).trans (hx' _ (far x))).trans ⟨fun h L' e => ?_, fun h => h _ rfl⟩
        cases e; exact h

/-- One step for each condition about points. -/
noncomputable abbrev linkSteps {α : Type} (stop : α) (i : Nat) (v : Int) : List Links → (List Links → α) → α
  | [], k => k []
  | L :: Ls, k => L.step stop i v fun o => linkSteps stop i v Ls fun Ls =>
    match o with
    | none => k Ls
    | some L => k (L :: Ls)

open Classical in
noncomputable abbrev links : Extra where
  State := List Links
  Good Ls := ∀ L ∈ Ls, L.Good
  Holds x Ls := Ls.all fun L => decide (L.Holds x)
  step := linkSteps
  spec {α} stop i v Ls := by
    induction Ls with
    | nil => intro _; exact .inr ⟨[], fun _ => rfl, nofun, fun _ => rfl⟩
    | cons L Ls ih =>
      intro good
      rcases L.step_spec stop i v (good L (.head _)) with ⟨hk, hx⟩ | ⟨o, hk, good', hx⟩
      · exact .inl ⟨fun k => hk _, fun x => by simp [hx x]⟩
      rcases ih fun L h => good L (.tail _ h) with ⟨hk', hx'⟩ | ⟨Ls', hk', goods, hx'⟩
      · exact .inl ⟨fun k => (hk _).trans (hk' _), fun x => by simp only [List.all_cons, hx' x, Bool.and_false]⟩
      · refine .inr ⟨o.toList ++ Ls', fun k => ?_, fun L' h => ?_, fun x => ?_⟩
        · refine (hk _).trans ((hk' _).trans ?_); cases o <;> rfl
        · rcases List.mem_append.mp h with h | h
          · exact good' L' (by simpa using h)
          · exact goods L' h
        · rw [List.all_cons, hx' x, List.all_append]; congr 1
          rw [Bool.eq_iff_iff, decide_eq_true_iff, hx x]; cases o <;> simp

/-- A condition made of comparisons. -/
inductive Event where
  | known (b : Bool)
  | test (t : Test)
  | and (a b : Event)
  | or (a b : Event)

def Event.eval (x : Point) : Event → Bool
  | .known b => b
  | .test t => decide (t.Holds x)
  | .and a b => a.eval x && b.eval x
  | .or a b => a.eval x || b.eval x

/-- One where the condition holds, and else zero. -/
def Event.term : Event → Term
  | .known b => .num (cond b 1 0)
  | .test ⟨a, .eq, b⟩ => .bin .max (.num 0) (.bin .sub (.num 1) (.bin .max (.bin .sub a b) (.bin .sub b a)))
  | .test ⟨a, .ne, b⟩ => .bin .min (.num 1) (.bin .max (.bin .sub a b) (.bin .sub b a))
  | .test ⟨a, .lt, b⟩ => .bin .max (.num 0) (.bin .min (.num 1) (.bin .sub b a))
  | .test ⟨a, .le, b⟩ => .bin .max (.num 0) (.bin .min (.num 1) (.bin .add (.bin .sub b a) (.num 1)))
  | .test ⟨a, .gt, b⟩ => .bin .max (.num 0) (.bin .min (.num 1) (.bin .sub a b))
  | .test ⟨a, .ge, b⟩ => .bin .max (.num 0) (.bin .min (.num 1) (.bin .add (.bin .sub a b) (.num 1)))
  | .and a b => .bin .min a.term b.term
  | .or a b => .bin .max a.term b.term

theorem Event.eval_term (x : Point) (e : Event) : e.term.eval x = cond (e.eval x) 1 0 := by
  induction e with
  | known b => rfl
  | test t =>
    by_cases h : t.Holds x
    · rw [show eval x (.test t) = true from decide_eq_true h, Bool.cond_true]
      obtain ⟨a, c, b⟩ := t
      cases c <;> simp only [Test.Holds] at h <;> simp only [term, Term.eval, Bin.eval] <;> omega
    · rw [show eval x (.test t) = false from decide_eq_false h, Bool.cond_false]
      obtain ⟨a, c, b⟩ := t
      cases c <;> simp only [Test.Holds] at h <;> simp only [term, Term.eval, Bin.eval] <;> omega
  | and a b ha hb | or a b ha hb =>
    simp only [term, Term.eval, Bin.eval, eval, ha, hb]; cases a.eval x <;> cases b.eval x <;> rfl

/-- A condition about points, as written. -/
inductive Net where
  | joined (directed : Bool) (needed : List Nat) (pairs : List (Nat × Nat × Event))
  | loopFree (directed : Bool) (pairs : List (Nat × Nat × Event))

def facts (x : Point) : List (Nat × Nat × Event) → List (Nat × Nat × Bool) :=
  List.map fun p => (p.1, p.2.1, p.2.2.eval x)

def Net.Holds (x : Point) : Net → Prop
  | .joined d needed pairs => Joined d needed (chosen (facts x pairs))
  | .loopFree d pairs => LoopFree d (chosen (facts x pairs))

def above (l : List Nat) : Nat := l.foldr (fun p w => max (p + 1) w) 0

theorem lt_above {l : List Nat} {p : Nat} (h : p ∈ l) : p < above l := by
  induction l with
  | nil => cases h
  | cons q l ih =>
    have : above (q :: l) = max (q + 1) (above l) := rfl
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- At first every point leads to itself alone. -/
def begin (joined directed : Bool) (needed : List Nat) (pairs : List (Nat × Nat × Event)) : Links :=
  let width := above (needed ++ pairs.flatMap fun p => [p.1, p.2.1])
  { joined, directed, width, live := List.range width
    reach := bits ((List.range width).map fun p => Nat.add (Nat.mul p width) p), need := bits needed
    pairs := pairs.map fun p => (p.1, p.2.1, p.2.2.term) }

def Net.start : Net → Links
  | .joined d needed pairs => begin true d needed pairs
  | .loopFree d pairs => begin false d [] pairs

theorem on_begin (w a b : Nat) : On w (bits ((List.range w).map fun p => Nat.add (Nat.mul p w) p)) a b ↔ a < w ∧ a = b := by
  simp only [On, testBit_bits, decide_eq_true_eq, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, hb, p, hp, e⟩
    have := (place hp hb).mp (show p * w + p = a * w + b from e); omega
  · rintro ⟨h, rfl⟩; exact ⟨h, h, a, h, rfl⟩

theorem picks_begin (x : Point) (pairs : List (Nat × Nat × Event)) :
    picks x (pairs.map fun p => (p.1, p.2.1, p.2.2.term)) = chosen (facts x pairs) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    show cond (off (p.2.2.term.eval x)) _ (_ :: _) = cond (p.2.2.eval x) (_ :: _) _
    rw [Event.eval_term, ih]; cases p.2.2.eval x <;> rfl

theorem begin_good (j d : Bool) (needed : List Nat) (pairs : List (Nat × Nat × Event)) :
    (begin j d needed pairs).Good where
  closed := by constructor <;> simp only [begin, on_begin] <;> grind
  small p h := List.mem_range.mp h
  ends q h := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    have lt : ∀ {a}, a ∈ [p.1, p.2.1] → a < (begin j d needed pairs).width := fun h =>
      lt_above (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨p, hp, h⟩)))
    have ends := fun a (h : a ∈ [p.1, p.2.1]) => And.intro (List.mem_range.mpr (lt h)) ((on_begin _ _ _).mpr ⟨lt h, rfl⟩)
    exact ⟨ends _ (.head _), ends _ (.tail _ (.head _))⟩
  need _ q h := by
    have h : (bits needed).testBit q = true := h
    rw [testBit_bits, decide_eq_true_iff] at h
    exact (on_begin _ _ _).mpr ⟨lt_above (List.mem_append.mpr (.inl h)), rfl⟩

theorem near_begin {d : Bool} {w : Nat} {ps : List (Nat × Nat)} {a b : Nat} :
    Way (Near d w (bits ((List.range w).map fun p => Nat.add (Nat.mul p w) p)) ps) a b ↔ Way (Leads d ps) a b := by
  constructor <;> refine Way.lift fun x y h => ?_
  · rcases h with h | h
    · exact ((on_begin _ _ _).mp h).2 ▸ .here _
    · exact .one h
  · exact .one (.inr h)

theorem Net.start_good (n : Net) : n.start.Good := by cases n <;> exact begin_good ..

theorem Net.start_holds (n : Net) (x : Point) : n.start.Holds x ↔ n.Holds x := by
  cases n with
  | joined d needed pairs =>
    simp only [start, Links.Holds, begin, Asks, near_begin, picks_begin, testBit_bits, decide_eq_true_eq, Holds, Joined]
    exact ⟨fun h a ha b hb => h a b ha hb, fun h a b ha hb => h a ha b hb⟩
  | loopFree d pairs => simp only [start, Links.Holds, begin, Asks, near_begin, picks_begin, Holds, LoopFree]

/-- Decide a condition by the steps above. -/
noncomputable def Net.test (n : Net) : Bool := linkSteps false 0 0 [n.start] (links.Holds zero)

theorem Net.test_eq (n : Net) : n.test = true ↔ n.Holds (set zero 0 0) := by
  have all : ∀ x, links.Holds x [n.start] = true ↔ n.Holds x := fun x => by
    rw [← start_holds]; simp
  rcases links.spec false 0 0 [n.start] (fun L h => by rw [List.mem_singleton.mp h]; exact n.start_good) with
    ⟨hk, hx⟩ | ⟨e, hk, _, hx⟩
  · rw [test, ← all, hx]; exact ⟨fun h => absurd ((hk _).symm.trans h) nofun, nofun⟩
  · rw [test, ← all, hx]; exact ⟨fun h => (hk _).symm.trans h, fun h => (hk _).trans h⟩

theorem chosen_sure (x : Point) (pairs : List (Nat × Nat)) :
    chosen (facts x (pairs.map fun p => (p.1, p.2, .known true))) = pairs := by
  induction pairs with
  | nil => rfl
  | cons p ps ih => show (p.1, p.2) :: chosen (facts x _) = _; rw [ih]

noncomputable instance (d : Bool) (needed : List Nat) (pairs : List (Nat × Nat)) : Decidable (Joined d needed pairs) :=
  decidable_of_iff ((Net.joined d needed (pairs.map fun p => (p.1, p.2, .known true))).test = true)
    ((Net.test_eq _).trans (by rw [Net.Holds, chosen_sure]))

noncomputable instance (d : Bool) (pairs : List (Nat × Nat)) : Decidable (LoopFree d pairs) :=
  decidable_of_iff ((Net.loopFree d (pairs.map fun p => (p.1, p.2, .known true))).test = true)
    ((Net.test_eq _).trans (by rw [Net.Holds, chosen_sure]))

noncomputable instance (x : Point) : (n : Net) → Decidable (n.Holds x)
  | .joined d needed pairs => inferInstanceAs (Decidable (Joined d needed (chosen (facts x pairs))))
  | .loopFree d pairs => inferInstanceAs (Decidable (LoopFree d (chosen (facts x pairs))))

/-- The list if each condition about points holds, else nothing. -/
noncomputable def tied {β : Type} (x : Point) (l : List β) : List Net → List β
  | [] => l
  | n :: ns => only (n.Holds x) (tied x l ns)

theorem tied_eq {β : Type} (x : Point) (l : List β) (nets : List Net) :
    tied x l nets = cond (links.Holds x (nets.map Net.start)) l [] := by
  induction nets with
  | nil => rfl
  | cons n ns ih =>
    have : links.Holds x ((n :: ns).map Net.start) = (decide (n.Holds x) && links.Holds x (ns.map Net.start)) := by
      show (_ && _) = _; congr 1; exact decide_eq_decide.mpr (n.start_holds x)
    rw [tied, ih, this, only]; by_cases h : n.Holds x <;> simp [h]

/-- The values of `target` at every way to make the choices that passes all conditions. -/
noncomputable def linked (box : Box) (nets : List Net) (groups : List (List Nat)) (tests : List Test) (target : Term) :
    List Int :=
  points box fun x => tied x (parted x (kept x [target.eval x] tests) groups) nets

theorem linked_table {α : Type} (s : Summary α) {l : List Int} {box order : Box} {deal : List Nat}
    {nets : List Net} {groups : List (List Nat)} {tests : List Test} {target : Term}
    (reads : l = linked box nets groups tests target) (h : reorders box order deal groups tests = true) :
    s.of l = entry links s (done links s) order deal groups tests (nets.map Net.start) target := by
  rw [reads, linked]; simp only [tied_eq]
  exact table_with links s h (more := nets.map Net.start)
    (fun L h => by obtain ⟨n, _, rfl⟩ := List.mem_map.mp h; exact n.start_good) target

end Nietslov.Table
