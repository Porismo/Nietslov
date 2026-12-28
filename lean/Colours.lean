
/-! Conditions that only ask two unknowns to differ treat all values alike. What
matters of a value is which of the open unknowns must not take it, one binary
digit for each. Values that agree in this have equally many continuations, so
one step may stand for all of them. `colours` proves this for every question
with such conditions, in which others may speak about a single unknown. -/
namespace Nietslov.Colours
open Nietslov.Table

/-- The place of `i` in a list as one binary digit. -/
def mark (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => cond (Nat.beq i j) 1 (2 * mark i js)

theorem mark_spec {i : Nat} : ∀ {js : List Nat}, js.Nodup → ∀ m,
    (mark i js).testBit m = true ↔ js[m]? = some i := by
  intro js
  induction js with
  | nil => intro _ m; simp [mark]
  | cons j js ih =>
    intro nd m
    rw [List.nodup_cons] at nd
    unfold mark
    cases h : Nat.beq i j with
    | true =>
      cases Nat.eq_of_beq_eq_true h
      cases m with
      | zero => simp
      | succ m =>
        simp only [Bool.cond_true, List.getElem?_cons_succ, Nat.testBit_succ]
        constructor
        · intro h; simp at h
        · intro h; exact absurd (List.mem_of_getElem? h) nd.1
    | false =>
      cases m with
      | zero =>
        have : i ≠ j := fun e => by subst e; simp at h
        simp [Ne.symm this]
      | succ m => simp [Nat.testBit_succ, ih nd.2]

/-- The later unknowns that must differ from `j`. -/
def near (j : Nat) (js : List Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: ps =>
    cond (Nat.beq a j) (mark b js) (cond (Nat.beq b j) (mark a js) 0) ||| near j js ps

theorem near_spec {j : Nat} {js : List Nat} (nd : js.Nodup) (hj : j ∉ js) (m : Nat) : ∀ ps : List (Nat × Nat),
    (near j js ps).testBit m = true ↔ ∃ p ∈ ps, (p.1 = j ∧ js[m]? = some p.2) ∨ (p.2 = j ∧ js[m]? = some p.1) := by
  intro ps
  induction ps with
  | nil => simp [near]
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    have at_j : js[m]? ≠ some j := fun h => hj (List.mem_of_getElem? h)
    simp only [near, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, exists_eq_or_imp]
    refine or_congr ?_ Iff.rfl
    cases ha : Nat.beq a j with
    | true =>
      cases Nat.eq_of_beq_eq_true ha
      simp only [Bool.cond_true, mark_spec nd, true_and]
      exact ⟨.inl, fun h => h.elim id fun h => absurd h.2 at_j⟩
    | false =>
      have na : a ≠ j := fun e => by subst e; simp at ha
      cases hb : Nat.beq b j with
      | true =>
        cases Nat.eq_of_beq_eq_true hb
        simp [mark_spec nd, na]
      | false =>
        have nb : b ≠ j := fun e => by subst e; simp at hb
        simp [na, nb]

/-- What each value forbids after one more unknown has the value `v`. -/
def after (n : Nat) (v : Int) (F : Int → Nat) (w : Int) : Nat := cond (decide (w = v)) n 0 ||| F w / 2

/-- No unknown has a value that `F` or an earlier unknown forbids. -/
def proper (ps : List (Nat × Nat)) : List Nat → (Int → Nat) → Point → Bool
  | [], _, _ => true
  | j :: js, F, x => !(F (x j)).testBit 0 && proper ps js (after (near j js ps) (x j) F) x

theorem proper_iff {ps : List (Nat × Nat)} : ∀ {js : List Nat}, js.Nodup → ∀ (F : Int → Nat) (x : Point),
    proper ps js F x = true ↔ (∀ m j, js[m]? = some j → (F (x j)).testBit m = false) ∧
      ∀ p ∈ ps, p.1 ≠ p.2 → p.1 ∈ js → p.2 ∈ js → x p.1 ≠ x p.2 := by
  intro js
  induction js with
  | nil => intro _ F x; simp [proper]
  | cons j js ih =>
    intro nd F x
    rw [List.nodup_cons] at nd
    simp only [proper, Bool.and_eq_true, Bool.not_eq_true', ih nd.2]
    have bit : ∀ m i, js[m]? = some i → ((after (near j js ps) (x j) F (x i)).testBit m = false ↔
        (x i = x j → ¬ ∃ p ∈ ps, (p.1 = j ∧ p.2 = i) ∨ (p.2 = j ∧ p.1 = i)) ∧ (F (x i)).testBit (m + 1) = false) := by
      intro m i hm
      have := near_spec nd.2 nd.1 m ps
      simp only [hm, Option.some.injEq] at this
      rw [after, Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_succ]
      refine and_congr ?_ Iff.rfl
      by_cases e : x i = x j
      · simp only [e, decide_true, Bool.cond_true, forall_const, ← Bool.not_eq_true, this]
        simp only [eq_comm]
      · simp [e]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨fun m i hm => ?_, fun p hp ne a b e => ?_⟩
      · cases m with
        | zero => cases (List.getElem?_cons_zero.symm.trans hm); exact h0
        | succ m => exact ((bit m i (by simpa using hm)).mp (h1 m i (by simpa using hm))).2
      · rcases List.mem_cons.mp a with a | a <;> rcases List.mem_cons.mp b with b | b
        · exact ne (a.trans b.symm)
        · obtain ⟨m, hm⟩ := List.getElem?_of_mem b
          exact ((bit m _ hm).mp (h1 m _ hm)).1 (a ▸ e.symm) ⟨p, hp, .inl ⟨a, rfl⟩⟩
        · obtain ⟨m, hm⟩ := List.getElem?_of_mem a
          exact ((bit m _ hm).mp (h1 m _ hm)).1 (b ▸ e) ⟨p, hp, .inr ⟨b, rfl⟩⟩
        · exact h2 p hp ne a b e
    · rintro ⟨h1, h2⟩
      refine ⟨h1 0 j rfl, fun m i hm => (bit m i hm).mpr ⟨fun e => ?_, h1 (m + 1) i (by simpa using hm)⟩, fun p hp ne a b =>
        h2 p hp ne (.tail _ a) (.tail _ b)⟩
      have hi := List.mem_of_getElem? hm
      have ne : i ≠ j := fun e => nd.1 (e ▸ hi)
      rintro ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact h2 p hp ne.symm (.head _) (.tail _ hi) e.symm
      · exact h2 p hp ne (.tail _ hi) (.head _) e

theorem proper_set {ps : List (Nat × Nat)} {j : Nat} {v : Int} : ∀ {js : List Nat}, j ∉ js →
    ∀ (F : Int → Nat) (x : Point), proper ps js F (set x j v) = proper ps js F x := by
  intro js
  induction js with
  | nil => intro _ F x; rfl
  | cons i js ih =>
    intro h F x
    rw [List.mem_cons, not_or] at h
    have : set x j v i = x i := by
      simp only [Nietslov.Table.set]
      cases e : Nat.beq i j with
      | true => exact absurd (Nat.eq_of_beq_eq_true e).symm h.1
      | false => rfl
    simp only [proper, this, ih h.2]

/-- The number of ways to choose the other unknowns. There is a mask for each
value, with one digit for each unknown. -/
def ways : List Nat → List Nat → Nat
  | [], _ => 1
  | n :: ns, M => (M.map fun m => cond (m.testBit 0) 0 (ways ns ((n ||| m / 2) :: (M.erase m).map (· / 2)))).sum

theorem ways_perm : ∀ (ns : List Nat) {M N : List Nat}, M.Perm N → ways ns M = ways ns N := by
  intro ns
  induction ns with
  | nil => intro M N _; rfl
  | cons n ns ih =>
    intro M N h
    simp only [ways]
    have : ∀ m, ways ns ((n ||| m / 2) :: (M.erase m).map (· / 2)) =
        ways ns ((n ||| m / 2) :: (N.erase m).map (· / 2)) := fun m => ih (((h.erase m).map _).cons _)
    simp only [this]
    exact (h.map _).sum_nat

/-- The later unknowns that must differ, for each unknown. -/
def rows (ps : List (Nat × Nat)) : List Nat → List Nat
  | [] => []
  | j :: js => near j js ps :: rows ps js

theorem sum_only {g : Int → Nat} {d vals : List Int} (nd : d.Nodup) (nv : vals.Nodup) (sub : ∀ v ∈ d, v ∈ vals)
    (h : ∀ v ∈ vals, v ∉ d → g v = 0) : (d.map g).sum = (vals.map g).sum := by
  have p : d.Perm (vals.filter (decide <| · ∈ d)) := by
    refine (List.perm_ext_iff_of_nodup nd (nv.filter _)).mpr fun v => ?_
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => ⟨sub v h, h⟩, And.right⟩
  rw [(p.map g).sum_nat]
  clear p nd nv sub
  induction vals with
  | nil => rfl
  | cons v vals ih =>
    have := ih fun w hw => h w (.tail _ hw)
    by_cases m : v ∈ d
    · simp [m, this]
    · simp [m, this, h v (.head _) m]

/-- The values that an unknown must not have are marked. -/
def Marked (vals : List Int) : Box → (Int → Nat) → Prop
  | [], _ => True
  | (_, d) :: box, F => (d.Nodup ∧ (∀ v ∈ d, v ∈ vals) ∧ ∀ v ∈ vals, v ∉ d → (F v).testBit 0 = true) ∧
    Marked vals box fun v => F v / 2

theorem Marked.mono {vals : List Int} : ∀ {box : Box} {F G : Int → Nat},
    (∀ w m, (F w).testBit m = true → (G w).testBit m = true) → Marked vals box F → Marked vals box G := by
  intro box
  induction box with
  | nil => intro F G _ _; trivial
  | cons c box ih =>
    intro F G le h
    refine ⟨⟨h.1.1, h.1.2.1, fun w hw nw => le w 0 (h.1.2.2 w hw nw)⟩, ih (fun w m hm => ?_) h.2⟩
    rw [← Nat.testBit_succ] at hm ⊢; exact le w _ hm

theorem length_proper {ps : List (Nat × Nat)} {vals : List Int} (nv : vals.Nodup) : ∀ {box : Box} {F : Int → Nat},
    (box.map (·.1)).Nodup → Marked vals box F → ∀ g : Point → Int,
    (points box fun x => cond (proper ps (box.map (·.1)) F x) [g x] []).length =
      ways (rows ps (box.map (·.1))) (vals.map F) := by
  intro box
  induction box with
  | nil => intro F _ _ g; rfl
  | cons c box ih =>
    obtain ⟨j, d⟩ := c
    intro F nd h g
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [points, List.length_flatMap, List.map_cons, rows, ways, List.map_map]
    generalize hn : near j (box.map (·.1)) ps = n
    have one : ∀ v, (points box fun x => cond (proper ps (j :: box.map (·.1)) F (set x j v)) [g (set x j v)] []).length =
        cond ((F v).testBit 0) 0 (ways (rows ps (box.map (·.1))) (vals.map (after n v F))) := by
      intro v
      have at_j : ∀ x, set x j v j = v := fun x => by simp [Nietslov.Table.set]
      simp only [proper, at_j, proper_set nd.1, hn]
      cases (F v).testBit 0 with
      | true => simp [points_nil]
      | false =>
        simp only [Bool.not_false, Bool.true_and, Bool.cond_false]
        refine ih nd.2 (Marked.mono (fun w m hm => ?_) h.2) fun x => g (set x j v)
        simp only [after, Nat.testBit_or, hm, Bool.or_true]
    simp only [one]
    rw [sum_only h.1.1 nv h.1.2.1 fun v hv nv => by simp [h.1.2.2 v hv nv]]
    congr 1
    refine List.map_congr_left fun v hv => ?_
    simp only [Function.comp]
    congr 1
    refine ways_perm _ ?_
    have split := List.perm_cons_erase hv
    refine (split.map _).trans ?_
    have here : after n v F v = n ||| F v / 2 := by simp [after]
    rw [List.map_cons, here]
    refine .cons _ ?_
    have others : (vals.erase v).map (after n v F) = ((vals.erase v).map F).map (· / 2) := by
      rw [List.map_map]
      refine List.map_congr_left fun w hw => ?_
      have : w ≠ v := ((nv.mem_erase_iff).mp hw).1
      simp [after, this]
    rw [others]
    refine List.Perm.map _ ?_
    have := (split.map F).erase (F v)
    rw [List.map_cons, List.erase_cons_head] at this
    exact this.symm

/-- Each mask and how many values have it. -/
abbrev Classes := List (Nat × Nat)

def each : Classes → List Nat
  | [] => []
  | p :: l => List.replicate p.2 p.1 ++ each l

/-- One value more. -/
noncomputable def put (a : Nat) : Classes → Classes :=
  @List.rec (Nat × Nat) (fun _ => Classes) [(a, 1)] fun p l more =>
    pass (pass (p :: more) (Nat.ble a p.1) ((a, 1) :: p :: l)) (Nat.beq a p.1) ((a, Nat.succ p.2) :: l)

/-- One value less. -/
noncomputable def less (m : Nat) : Classes → Classes :=
  @List.rec (Nat × Nat) (fun _ => Classes) [] fun p l more =>
    pass (p :: more) (Nat.beq m p.1) (pass ((m, Nat.pred p.2) :: l) (Nat.ble p.2 1) (pass l (Nat.beq p.2 0) more))

/-- Go on to the next unknown. Masks that now agree lie side by side. -/
noncomputable def halve : Classes → Classes :=
  @List.rec (Nat × Nat) (fun _ => Classes) [] fun p _ more =>
    @List.rec (Nat × Nat) (fun _ => Classes) [(Nat.shiftRight p.1 1, p.2)] (fun q l _ =>
      pass ((Nat.shiftRight p.1 1, p.2) :: q :: l) (Nat.beq (Nat.shiftRight p.1 1) q.1) ((q.1, Nat.add p.2 q.2) :: l)) more

theorem mem_each {p : Nat × Nat} {l : Classes} (h : p ∈ l) (some : p.2 ≠ 0) : p.1 ∈ each l := by
  induction l with
  | nil => cases h
  | cons q l ih =>
    rw [each, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl (List.mem_replicate.mpr ⟨some, rfl⟩)
    · exact .inr (ih h)

theorem each_put (a : Nat) (l : Classes) : (each (put a l)).Perm (a :: each l) := by
  induction l with
  | nil => exact .refl _
  | cons p l ih =>
    show (each (pass (pass (p :: put a l) (Nat.ble a p.1) ((a, 1) :: p :: l)) (Nat.beq a p.1) ((a, Nat.succ p.2) :: l))).Perm _
    simp only [pass_eq]
    cases h : Nat.beq a p.1 with
    | true =>
      have := Nat.eq_of_beq_eq_true h
      simp only [Bool.cond_true, each, List.replicate_succ, List.cons_append, this]; exact .refl _
    | false =>
      cases Nat.ble a p.1 with
      | true => exact .refl _
      | false => exact (ih.append_left _).trans List.perm_middle

theorem each_less (m : Nat) {l : Classes} (h : m ∈ each l) : (each l).Perm (m :: each (less m l)) := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    show (each (p :: l)).Perm (m :: each (pass (p :: less m l) (Nat.beq m p.1)
      (pass ((m, Nat.pred p.2) :: l) (Nat.ble p.2 1) (pass l (Nat.beq p.2 0) (less m l)))))
    obtain ⟨k, c⟩ := p
    simp only [each, List.mem_append, List.mem_replicate] at h
    simp only [pass_eq]
    cases e : Nat.beq m k with
    | true =>
      cases Nat.eq_of_beq_eq_true e
      match c with
      | 0 => simpa [each] using ih (by simpa using h)
      | 1 => exact .refl _
      | c + 2 => exact .refl _
    | false =>
      have : m ≠ k := fun h => by subst h; simp at e
      have := ih (h.elim (fun h => absurd h.2 this) id)
      exact (this.append_left _).trans List.perm_middle

theorem each_halve (l : Classes) : each (halve l) = (each l).map (· / 2) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [each, List.map_append, List.map_replicate, ← ih]
    show each (@List.rec (Nat × Nat) (fun _ => Classes) [(Nat.shiftRight p.1 1, p.2)] (fun q l _ =>
      pass ((Nat.shiftRight p.1 1, p.2) :: q :: l) (Nat.beq (Nat.shiftRight p.1 1) q.1) ((q.1, Nat.add p.2 q.2) :: l)) (halve l)) = _
    have half : Nat.shiftRight p.1 1 = p.1 / 2 := Nat.shiftRight_eq_div_pow p.1 1
    cases halve l with
    | nil => simp only [half]; rfl
    | cons q l =>
      simp only [half, pass_eq]
      cases h : Nat.beq (p.1 / 2) q.1 with
      | false => rfl
      | true =>
        rw [Nat.eq_of_beq_eq_true h]
        show List.replicate (p.2 + q.2) q.1 ++ _ = _
        rw [← List.replicate_append_replicate, List.append_assoc]; rfl

/-- The same list with its numbers worked out, so that equal lists look equal. -/
noncomputable def settled {α : Type} : Classes → (Classes → α) → α :=
  @List.rec (Nat × Nat) (fun _ => (Classes → α) → α) (fun k => k []) fun p _ more k =>
    forceNat p.1 fun m => forceNat p.2 fun c => more fun l => k ((m, c) :: l)

theorem settled_eq {α : Type} (l : Classes) : ∀ k : Classes → α, settled l k = k l := by
  induction l with
  | nil => intro k; rfl
  | cons p l ih =>
    intro k
    show forceNat p.1 (fun m => forceNat p.2 fun c => settled l fun l => k ((m, c) :: l)) = _
    rw [forceNat_eq, forceNat_eq, ih]

/-- The number of choices, with one step for all values that agree. -/
noncomputable def run : List Nat → Classes → Nat :=
  @List.rec Nat (fun _ => Classes → Nat) (fun _ => 1) fun n _ more l =>
    @List.rec (Nat × Nat) (fun _ => Nat) 0 (fun p _ sum =>
      pass (Nat.add (Nat.mul p.2 (settled (put (Nat.lor n (Nat.shiftRight p.1 1)) (halve (less p.1 l))) more)) sum)
        (Nat.beq (Nat.land p.1 1) 1) sum) l

theorem run_eq : ∀ (ns : List Nat) (l : Classes), run ns l = ways ns (each l) := by
  intro ns
  induction ns with
  | nil => intro l; rfl
  | cons n ns ih =>
    intro l
    simp only [ways]
    generalize hg : (fun m => cond (m.testBit 0) 0 (ways ns ((n ||| m / 2) :: ((each l).erase m).map (· / 2)))) = g
    have go : ∀ k : Classes, (∀ p ∈ k, p ∈ l) →
        @List.rec (Nat × Nat) (fun _ => Nat) 0 (fun p _ sum =>
          pass (Nat.add (Nat.mul p.2 (settled (put (Nat.lor n (Nat.shiftRight p.1 1)) (halve (less p.1 l))) (run ns))) sum)
            (Nat.beq (Nat.land p.1 1) 1) sum) k = ((each k).map g).sum := by
      intro k
      induction k with
      | nil => intro _; rfl
      | cons p k ik =>
        intro sub
        have rest := ik fun q hq => sub q (.tail _ hq)
        show pass (Nat.add (Nat.mul p.2 (settled _ _)) (List.rec _ _ k)) _ (List.rec _ _ k) = _
        rw [rest, each, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate_nat, pass_eq, settled_eq, ih,
          ← hg]
        have odd : Nat.beq (Nat.land p.1 1) 1 = p.1.testBit 0 := by
          have := taken_eq p.1 0
          rwa [taken] at this
        rw [odd]
        cases bit : p.1.testBit 0 with
        | true => simp only [bit, Bool.cond_true, Nat.mul_zero, Nat.zero_add]
        | false =>
          simp only [bit, Bool.cond_false]
          by_cases zero : p.2 = 0
          · simp [zero]
          have here := mem_each (sub p (.head _)) zero
          congr 1
          refine congrArg (p.2 * ·) (ways_perm _ ?_)
          refine (each_put _ _).trans ?_
          rw [each_halve, show Nat.shiftRight p.1 1 = p.1 / 2 from Nat.shiftRight_eq_div_pow p.1 1]
          refine .cons _ (.map _ ?_)
          have := (each_less p.1 here).erase p.1
          rw [List.erase_cons_head] at this
          exact this.symm
    exact go l fun _ h => h

noncomputable def classes : List Nat → Classes := @List.rec Nat (fun _ => Classes) [] fun m _ more => put m more

theorem each_classes (M : List Nat) : (each (classes M)).Perm M := by
  induction M with
  | nil => exact .refl _
  | cons m M ih => exact (each_put m _).trans (ih.cons m)

/-- Two unknowns that must differ. -/
def pair : Test → Option (Nat × Nat)
  | ⟨.var i, .ne, .var j⟩ => some (i, j)
  | _ => none

def couples : List Nat → List (Nat × Nat)
  | [] => []
  | i :: g => g.map (fun j => (i, j)) ++ couples g

def pairs (groups : List (List Nat)) (tests : List Test) : List (Nat × Nat) :=
  tests.filterMap pair ++ groups.flatMap couples

/-- The other conditions. Each may speak about one unknown. -/
def others (tests : List Test) : List Test := tests.filter fun t => (pair t).isNone

def about (j : Nat) (t : Test) : Bool := t.left.alone j && t.right.alone j

noncomputable def same (a b : Int) : Bool :=
  @Int.rec (fun _ => Bool) (fun m => @Int.rec (fun _ => Bool) (Nat.beq m) (fun _ => false) b)
    (fun m => @Int.rec (fun _ => Bool) (fun _ => false) (Nat.beq m) b) a

theorem same_iff (a b : Int) : same a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [same, -Int.ofNat_eq_natCast]

/-- Whether the value stands in the list. -/
noncomputable def has (v : Int) : List Int → Bool :=
  @List.rec Int (fun _ => Bool) false fun w _ more => @Bool.rec (fun _ => Bool) more true (same v w)

theorem has_iff (v : Int) (d : List Int) : has v d = true ↔ v ∈ d := by
  induction d with
  | nil => simp [has]
  | cons w d ih =>
    show @Bool.rec (fun _ => Bool) (has v d) true (same v w) = true ↔ _
    rw [List.mem_cons, ← same_iff, ← ih]
    cases same v w <;> simp

/-- How many of the values stand in the list. -/
noncomputable def found (d : List Int) : List Int → Nat :=
  @List.rec Int (fun _ => Nat) 0 fun v _ more => @Bool.rec (fun _ => Nat) more (Nat.succ more) (has v d)

theorem found_eq (d vals : List Int) : found d vals = (vals.filter fun v => has v d).length := by
  induction vals with
  | nil => rfl
  | cons v vals ih =>
    show @Bool.rec (fun _ => Nat) (found d vals) (Nat.succ (found d vals)) (has v d) = _
    rw [ih, List.filter_cons]
    cases has v d <;> rfl

/-- A list with as many entries as values found in it repeats none and has no others. -/
theorem known {d vals : List Int} (nv : vals.Nodup) (h : found d vals = d.length) : d.Nodup ∧ ∀ v ∈ d, v ∈ vals := by
  have less : ∀ v ∈ d, ¬∀ w ∈ vals.filter fun v => has v d, w ∈ d.erase v := fun v hv sub => by
    have := List.Nodup.length_le_of_subset (nv.filter _) sub
    rw [← found_eq, h, List.length_erase_of_mem hv] at this
    have := List.length_pos_of_mem hv
    omega
  have mem : ∀ {w}, w ∈ vals.filter (fun v => has v d) → w ∈ d := fun hw => (has_iff _ _).mp (List.mem_filter.mp hw).2
  constructor
  · refine List.nodup_iff_count.mpr fun v => Nat.le_of_not_lt fun two => ?_
    refine less v (List.count_pos_iff.mp (by omega)) fun w hw => ?_
    by_cases e : w = v
    · subst e; exact List.count_pos_iff.mp (by rw [List.count_erase_self]; omega)
    · exact (List.mem_erase_of_ne e).mpr (mem hw)
  · refine fun v hv => Classical.byContradiction fun out => less v hv fun w hw => ?_
    refine (List.mem_erase_of_ne fun e => out ?_).mpr (mem hw)
    exact e ▸ (List.mem_filter.mp hw).1

def rising : List Int → Bool
  | a :: b :: l => decide (a < b) && rising (b :: l)
  | _ => true

theorem rising_nodup {l : List Int} (h : rising l = true) : l.Nodup := by
  have go : ∀ l : List Int, rising l = true → l.Pairwise (· < ·) := by
    intro l
    induction l with
    | nil => exact fun _ => .nil
    | cons a l ih =>
      cases l with
      | nil => exact fun _ => List.pairwise_singleton _ _
      | cons b l =>
        intro h
        rw [rising, Bool.and_eq_true, decide_eq_true_eq] at h
        have rest := ih h.2
        refine List.pairwise_cons.mpr ⟨fun c hc => ?_, rest⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact h.1
        · exact Int.lt_trans h.1 ((List.pairwise_cons.mp rest).1 c hc)
  exact List.nodup_iff_pairwise_ne.mpr ((go _ h).imp Int.ne_of_lt)

/-- The unknowns that must not have the value `v`. -/
noncomputable def start (ts : List Test) (v : Int) : Box → Nat
  | [] => 0
  | (j, d) :: box =>
    cond (has v d && (ts.filter (about j)).all fun t => decide (t.Holds (set zero j v))) 0 1 ||| 2 * start ts v box

/-- All conditions are of these two kinds, and every value is known. -/
noncomputable def fair (vals : List Int) (box order : Box) (groups : List (List Nat)) (tests : List Test) : Bool :=
  box.isPerm order && decide (order.map (·.1)).Nodup && rising vals &&
  order.all (fun | (_, d) => Nat.beq (found d vals) d.length) &&
  (pairs groups tests).all (fun p => !Nat.beq p.1 p.2 && (order.map (·.1)).contains p.1 && (order.map (·.1)).contains p.2) &&
  (others tests).all fun t => order.any fun c => about c.1 t

noncomputable def listed {α : Type} : List Nat → (List Nat → α) → α :=
  @List.rec Nat (fun _ => (List Nat → α) → α) (fun k => k []) fun n _ more k => forceNat n fun n => more fun l => k (n :: l)

theorem listed_eq {α : Type} (l : List Nat) : ∀ k : List Nat → α, listed l k = k l := by
  induction l with
  | nil => intro k; rfl
  | cons n l ih =>
    intro k
    show forceNat n (fun n => listed l fun l => k (n :: l)) = _
    rw [forceNat_eq, ih]

/-- The number of choices for the whole question. -/
noncomputable def colourings (vals : List Int) (order : Box) (groups : List (List Nat)) (tests : List Test) : Nat :=
  listed (rows (pairs groups tests) (order.map (·.1))) fun ns =>
    settled (classes (vals.map fun v => start (others tests) v order)) (run ns)

theorem start_head (ts : List Test) (v : Int) (c : Nat × List Int) (box : Box) :
    ((start ts v (c :: box)).testBit 0 = false ↔ v ∈ c.2 ∧ ∀ t ∈ ts, about c.1 t = true → t.Holds (set zero c.1 v)) ∧
      start ts v (c :: box) / 2 = start ts v box := by
  obtain ⟨j, d⟩ := c
  constructor
  · rw [start, Nat.testBit_or, Nat.testBit_zero (2 * _), Nat.mul_mod_right]
    generalize hb : (has v d && (ts.filter (about j)).all fun t => decide (t.Holds (set zero j v))) = b
    have : (v ∈ d ∧ ∀ t ∈ ts, about j t = true → t.Holds (set zero j v)) ↔ b = true := by
      rw [← hb, Bool.and_eq_true, has_iff, List.all_eq_true]
      simp only [List.mem_filter, decide_eq_true_eq, and_imp]
    rw [this]; cases b <;> simp
  · refine Nat.eq_of_testBit_eq fun m => ?_
    rw [← Nat.testBit_succ, start, Nat.testBit_or, Nat.testBit_succ (2 * _), Nat.mul_div_cancel_left _ (by decide)]
    generalize (has v d && (ts.filter (about j)).all fun t => decide (t.Holds (set zero j v))) = b
    cases b <;> simp [Nat.testBit_succ]

theorem start_marked {vals : List Int} (ts : List Test) : ∀ {box : Box},
    (∀ c ∈ box, c.2.Nodup ∧ ∀ v ∈ c.2, v ∈ vals) → Marked vals box fun v => start ts v box := by
  intro box
  induction box with
  | nil => intro _; trivial
  | cons c box ih =>
    intro h
    refine ⟨⟨(h c (.head _)).1, (h c (.head _)).2, fun v _ out => ?_⟩, ?_⟩
    · rw [← Bool.not_eq_false, (start_head ts v c box).1]; exact fun h => out h.1
    · simp only [(start_head ts _ c box).2]; exact ih fun c hc => h c (.tail _ hc)

theorem start_holds {ts : List Test} {x : Point} : ∀ {box : Box}, Fits box x →
    ((∀ m j, (box.map (·.1))[m]? = some j → (start ts (x j) box).testBit m = false) ↔
      ∀ c ∈ box, ∀ t ∈ ts, about c.1 t = true → t.Holds (set zero c.1 (x c.1))) := by
  intro box
  induction box with
  | nil => intro _; simp
  | cons c box ih =>
    intro fit
    rw [List.forall_mem_cons, ← ih fun c hc => fit c (.tail _ hc)]
    constructor
    · intro h
      exact ⟨((start_head ts _ c box).1.mp (h 0 c.1 rfl)).2, fun m j hm => by
        have := h (m + 1) j (by simpa using hm)
        rwa [Nat.testBit_succ, (start_head ts _ c box).2] at this⟩
    · rintro ⟨h, more⟩ m j hm
      cases m with
      | zero => cases (List.getElem?_cons_zero.symm.trans hm); exact (start_head ts _ c box).1.mpr ⟨fit c (.head _), h⟩
      | succ m => rw [Nat.testBit_succ, (start_head ts _ c box).2]; exact more m j (by simpa using hm)

theorem about_holds {t : Test} {j : Nat} (h : about j t = true) (x : Point) : t.Holds (set zero j (x j)) ↔ t.Holds x := by
  obtain ⟨a, c, b⟩ := t
  simp only [about, Bool.and_eq_true] at h
  cases c <;> simp only [Test.Holds, Term.eval_alone h.1 x, Term.eval_alone h.2 x]

theorem couples_spec (x : Point) (g : List Nat) : (g.map x).Nodup ↔ ∀ p ∈ couples g, x p.1 ≠ x p.2 := by
  induction g with
  | nil => simp [couples]
  | cons i g ih =>
    rw [List.map_cons, List.nodup_cons, ih, couples, List.forall_mem_append]
    refine and_congr ?_ Iff.rfl
    simp only [List.mem_map, not_exists, not_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall_congr' fun j => forall_congr' fun _ => ne_comm

theorem pair_holds {t : Test} {p : Nat × Nat} (h : pair t = some p) (x : Point) : t.Holds x ↔ x p.1 ≠ x p.2 := by
  unfold pair at h; split at h
  · cases h; rfl
  · cases h

/-- The number of allowed choices of a question whose conditions treat all values alike. -/
theorem colours {l : List Int} {vals : List Int} {box order : Box} {groups : List (List Nat)} {tests : List Test}
    {target : Term} (reads : l = outputs box groups tests target) {n : Nat}
    (h : (fair vals box order groups tests && Nat.beq (colourings vals order groups tests) n) = true) : l.length = n := by
  simp only [fair, Bool.and_eq_true, List.isPerm_iff, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.contains_iff_mem, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨perm, nd⟩, nv⟩, doms⟩, two⟩, one⟩, count⟩ := h
  have nv := rising_nodup nv
  have doms := fun c hc => known nv (Nat.eq_of_beq_eq_true (doms c hc))
  rw [← Nat.eq_of_beq_eq_true count]
  have point : ∀ x, Fits order x → parted x (kept x [target.eval x] tests) groups =
      cond (proper (pairs groups tests) (order.map (·.1)) (fun v => start (others tests) v order) x) [target.eval x] [] := by
    intro x fit
    have all : proper (pairs groups tests) (order.map (·.1)) (fun v => start (others tests) v order) x =
        ((groups.map (Group.mk 0)).all (fun g => g.Holds x) && (tests.map Test.row).all (Row.holds x)) := by
      rw [Bool.eq_iff_iff, proper_iff nd, start_holds fit, Bool.and_eq_true, and_comm]
      simp only [List.all_map, List.all_eq_true, Function.comp, Test.row_holds, decide_eq_true_eq]
      have grouped : ∀ g, Group.Holds x ⟨0, g⟩ ↔ ∀ p ∈ couples g, x p.1 ≠ x p.2 := fun g => by
        rw [← couples_spec]; simp [Group.Holds]
      simp only [grouped]
      constructor
      · rintro ⟨h2, h1⟩
        have h2 : ∀ p ∈ pairs groups tests, x p.1 ≠ x p.2 := fun p hp =>
          h2 p hp (fun e => by have := (two p hp).1.1; simp [e] at this) (two p hp).1.2 (two p hp).2
        refine ⟨fun g hg p hp => h2 p (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, hp⟩)), fun t ht => ?_⟩
        cases e : pair t with
        | some p => exact (pair_holds e x).mpr (h2 p (List.mem_append_left _ (List.mem_filterMap.mpr ⟨t, ht, e⟩)))
        | none =>
          have other : t ∈ others tests := List.mem_filter.mpr ⟨ht, by simp [e]⟩
          obtain ⟨c, hc, ab⟩ := one t other
          exact (about_holds ab x).mp (h1 c hc t other ab)
      · rintro ⟨hg, ht⟩
        refine ⟨fun p hp _ _ _ => ?_, fun c _ t other ab => (about_holds ab x).mpr (ht t (List.mem_filter.mp other).1)⟩
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨t, hm, e⟩ := List.mem_filterMap.mp hp
          exact (pair_holds e x).mp (ht t hm)
        · obtain ⟨g, hm, hp⟩ := List.mem_flatMap.mp hp
          exact hg g hm p hp
    rw [all, parted_eq, kept_eq]
    cases (groups.map (Group.mk 0)).all (fun g => g.Holds x) <;> rfl
  rw [reads, outputs, (points_perm perm ((perm.map _).nodup_iff.mpr nd) _).length_eq, points_congr nd point,
    length_proper nv nd (start_marked _ doms), colourings, listed_eq, settled_eq, run_eq]
  exact ways_perm _ (each_classes _).symm
end Nietslov.Colours
