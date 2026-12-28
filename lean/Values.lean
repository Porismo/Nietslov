/-! A draw can be read value by value: each value goes to one open unknown or to
none. What is left then depends only on what the open unknowns still need. -/
namespace Nietslov.Values
open Nietslov.Table

/-- The ways to give the unknowns different values from the list such that `P` holds. -/
def handed (J : List Nat) (V : List Int) (P : Point → Bool) : Nat :=
  (points (J.map fun j => (j, V)) fun x => cond (decide (J.map x).Nodup && P x) [(0 : Int)] []).length

theorem set_self (x : Point) (j : Nat) (v : Int) : set x j v j = v := by simp [Nietslov.Table.set]

theorem set_other {i j : Nat} (h : i ≠ j) (x : Point) (v : Int) : set x j v i = x i := by
  simp only [Nietslov.Table.set]
  cases e : Nat.beq i j with
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h
  | false => rfl

theorem map_set {J : List Nat} {j : Nat} (h : j ∉ J) (x : Point) (v : Int) : J.map (set x j v) = J.map x :=
  List.map_congr_left fun _ hi => set_other (by rintro rfl; exact h hi) x v

theorem names (J : List Nat) (V : List Int) : (J.map fun j => (j, V)).map (·.1) = J := by
  simp [Function.comp_def]

theorem handed_congr {J : List Nat} (nj : J.Nodup) {V : List Int} {P Q : Point → Bool}
    (h : ∀ x, (∀ j ∈ J, x j ∈ V) → (J.map x).Nodup → P x = Q x) : handed J V P = handed J V Q := by
  unfold handed
  rw [points_congr (by rw [names]; exact nj)]
  intro x fit
  by_cases nd : (J.map x).Nodup
  · rw [h x (fun j hj => fit (j, V) (List.mem_map_of_mem hj)) nd]
  · simp [nd]

theorem handed_perm {J K : List Nat} (h : J.Perm K) (nj : J.Nodup) (V : List Int) (P : Point → Bool) :
    handed J V P = handed K V P := by
  unfold handed
  rw [(points_perm (h.map _) (by rw [names]; exact nj) _).length_eq]
  simp only [(h.map _).nodup_iff]

theorem handed_none {J : List Nat} (nj : J.Nodup) {V : List Int} {P : Point → Bool}
    (h : ∀ x, (∀ j ∈ J, x j ∈ V) → P x = false) : handed J V P = 0 := by
  rw [handed_congr nj (Q := fun _ => false) fun x hx _ => h x hx]
  simp [handed, points_nil]

theorem handed_first {J : List Nat} {j : Nat} (h : j ∉ J) (V : List Int) (P : Point → Bool) :
    handed (j :: J) V P = (V.map fun u => handed J V fun x => decide (u ∉ J.map x) && P (set x j u)).sum := by
  simp only [handed, List.map_cons, points, List.length_flatMap, set_self, map_set h, List.nodup_cons]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  congr 2; funext x
  by_cases a : u ∈ J.map x <;> by_cases b : (J.map x).Nodup <;> simp [a, b]

theorem sum_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_swap {α β : Type} (l : List α) (m : List β) (f : α → β → Nat) :
    (l.map fun a => (m.map fun b => f a b).sum).sum = (m.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l with
  | nil => simp [List.map_const', List.sum_replicate_nat]
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, sum_add]

/-- The next value stays out, or one of the unknowns has it. -/
theorem handed_cons {v : Int} {V : List Int} (hv : v ∉ V) : ∀ {J : List Nat}, J.Nodup → ∀ P : Point → Bool,
    handed J (v :: V) P = handed J V P + (J.map fun j => handed (J.erase j) V fun x => P (set x j v)).sum := by
  intro J
  induction J with
  | nil => intro _ P; rfl
  | cons j J ih =>
    intro nd P
    have ⟨hj, nJ⟩ := List.nodup_cons.mp nd
    rw [handed_first hj, List.map_cons, List.sum_cons, ih nJ]
    have out : (J.map fun i => handed (J.erase i) V fun x => decide (v ∉ J.map (set x i v)) && P (set (set x i v) j v)).sum = 0 := by
      refine List.sum_eq_zero_iff_forall_eq_nat.mpr fun n hn => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
      refine handed_none (nJ.erase i) fun x _ => ?_
      have : v ∈ J.map (set x i v) := List.mem_map.mpr ⟨i, hi, set_self x i v⟩
      simp [this]
    have own : (handed J V fun x => decide (v ∉ J.map x) && P (set x j v)) = handed J V fun x => P (set x j v) := by
      refine handed_congr nJ fun x hx _ => ?_
      have : v ∉ J.map x := fun h => by obtain ⟨i, hi, e⟩ := List.mem_map.mp h; exact hv (e ▸ hx i hi)
      simp [this]
    have rest : ∀ u ∈ V, (handed J (v :: V) fun x => decide (u ∉ J.map x) && P (set x j u)) =
        (handed J V fun x => decide (u ∉ J.map x) && P (set x j u)) +
          (J.map fun i => handed (J.erase i) V fun x => decide (u ∉ (J.erase i).map x) && P (set (set x j u) i v)).sum := by
      intro u hu
      rw [ih nJ]
      congr 2
      refine List.map_congr_left fun i hi => ?_
      congr 1; funext x
      have ne : j ≠ i := fun e => hj (e ▸ hi)
      rw [set_comm (Ne.symm ne)]
      have p := (List.perm_cons_erase hi).map (set x i v)
      have : u ∈ J.map (set x i v) ↔ u ∈ (J.erase i).map x := by
        rw [p.mem_iff, List.map_cons, set_self, map_set (nJ.not_mem_erase), List.mem_cons]
        exact ⟨fun h => h.resolve_left fun e => hv (e ▸ hu), .inr⟩
      simp only [this]
    rw [out, own, List.map_congr_left rest, sum_add, ← handed_first hj, List.map_cons, List.sum_cons, List.erase_cons_head,
      sum_swap]
    have each : ∀ i ∈ J, (V.map fun u => handed (J.erase i) V fun x => decide (u ∉ (J.erase i).map x) &&
        P (set (set x j u) i v)).sum = handed ((j :: J).erase i) V fun x => P (set x i v) := by
      intro i hi
      have ne : j ≠ i := fun e => hj (e ▸ hi)
      rw [List.erase_cons_tail (by simpa using ne), handed_first fun h => hj (List.mem_of_mem_erase h)]
    rw [List.map_congr_left each]
    omega

/-- Open unknowns whose values must have the sum. -/
abbrev Team := List Nat × Int

def met (ts : List Team) (x : Point) : Bool := ts.all fun t => decide ((t.1.map x).sum = t.2)

/-- The ways to deal out the values. Each team has so many open places and needs so much. -/
def shared : List Int → List (Nat × Int) → Nat
  | [], ts => cond (ts.all fun t => decide (t = (0, 0))) 1 0
  | v :: V, ts => shared V ts + (ts.map fun t => t.1 * shared V ((t.1 - 1, t.2 - v) :: ts.erase t)).sum

theorem shared_perm : ∀ (V : List Int) {ts us : List (Nat × Int)}, ts.Perm us → shared V ts = shared V us := by
  intro V
  induction V with
  | nil =>
    intro ts us h
    have : (ts.all fun t => decide (t = (0, 0))) = us.all fun t => decide (t = (0, 0)) := by
      rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, h.mem_iff]
    simp only [shared, this]
  | cons v V ih =>
    intro ts us h
    have : ∀ t, shared V ((t.1 - 1, t.2 - v) :: ts.erase t) = shared V ((t.1 - 1, t.2 - v) :: us.erase t) :=
      fun t => ih ((h.erase t).cons _)
    simp only [shared, ih h, this]
    exact congrArg (_ + ·) (h.map _).sum_nat

theorem sum_perm {l m : List Int} (h : l.Perm m) : l.sum = m.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.sum_cons, ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans _ _ h h' => exact h.trans h'

theorem sum_flatMap {α : Type} (l : List α) (f : α → List Nat) (g : Nat → Nat) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append_nat, ih, List.map_cons, List.sum_cons]

/-- Only the number of open places and the sum matter. -/
theorem handed_teams : ∀ {V : List Int}, V.Nodup → ∀ {ts : List Team} {J : List Nat}, J.Nodup → J.Perm (ts.flatMap (·.1)) →
    handed J V (met ts) = shared V (ts.map fun t => (t.1.length, t.2)) := by
  intro V
  induction V with
  | nil =>
    intro _ ts J _ perm
    cases J with
    | nil =>
      have empty : ∀ t ∈ ts, t.1 = [] := fun t ht => List.eq_nil_iff_forall_not_mem.mpr fun j hj =>
        absurd (perm.mem_iff.mpr (List.mem_flatMap.mpr ⟨t, ht, hj⟩)) (by simp)
      have : met ts zero = (ts.map fun t => (t.1.length, t.2)).all fun t => decide (t = (0, 0)) := by
        rw [met, List.all_map, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        refine forall_congr' fun t => forall_congr' fun ht => ?_
        simp [empty t ht, eq_comm]
      simp only [handed, List.map_nil, points, shared, this, List.nodup_nil, decide_true, Bool.true_and]
      cases (ts.map fun t => (t.1.length, t.2)).all fun t => decide (t = (0, 0)) <;> rfl
    | cons j J =>
      obtain ⟨t, ht, hj⟩ := List.mem_flatMap.mp (perm.mem_iff.mp (List.mem_cons_self (a := j) (l := J)))
      have : ((ts.map fun t => (t.1.length, t.2)).all fun t => decide (t = (0, 0))) = false := by
        refine List.all_eq_false.mpr ⟨_, List.mem_map_of_mem ht, ?_⟩
        have := List.length_pos_of_mem hj
        simp only [decide_eq_true_eq, Prod.mk.injEq]; omega
      rw [shared, this]; rfl
  | cons v V ih =>
    intro nv ts J nj perm
    have ⟨hv, nV⟩ := List.nodup_cons.mp nv
    rw [handed_cons hv nj, shared, ih nV nj perm, (perm.map _).sum_nat, sum_flatMap, List.map_map]
    refine congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun t ht => ?_))
    have split := List.perm_cons_erase ht
    have flat : J.Perm (t.1 ++ (ts.erase t).flatMap (·.1)) := perm.trans (split.flatMap_right _)
    have nd := flat.nodup_iff.mp nj
    have one : ∀ j ∈ t.1, (handed (J.erase j) V fun x => met ts (set x j v)) =
        shared V ((t.1.length - 1, t.2 - v) :: (ts.map fun t => (t.1.length, t.2)).erase (t.1.length, t.2)) := by
      intro j hj
      have own := List.perm_cons_erase hj
      have nt := (List.nodup_append.mp nd).1
      have other : ∀ u ∈ ts.erase t, j ∉ u.1 := fun u hu h =>
        (List.nodup_append.mp nd).2.2 j hj j (List.mem_flatMap.mpr ⟨u, hu, h⟩) rfl
      have same : (fun x => met ts (set x j v)) = met ((t.1.erase j, t.2 - v) :: ts.erase t) := by
        funext x
        have : met ts (set x j v) = met (t :: ts.erase t) (set x j v) := by
          rw [met, met, Bool.eq_iff_iff]; simp only [List.all_eq_true, split.mem_iff]
        rw [this, met, met, List.all_cons, List.all_cons, sum_perm (own.map _), List.map_cons, List.sum_cons, set_self,
          map_set nt.not_mem_erase]
        refine congr (congrArg _ (decide_eq_decide.mpr (by dsimp only; omega))) ?_
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        refine forall_congr' fun u => forall_congr' fun hu => ?_
        rw [map_set (other u hu)]
      have left : (J.erase j).Perm (((t.1.erase j, t.2 - v) :: ts.erase t).flatMap (·.1)) := by
        refine (flat.erase j).trans ?_
        rw [List.erase_append_left _ hj]; exact .refl _
      rw [same, ih nV (nj.erase j) left, List.map_cons, List.length_erase_of_mem hj]
      refine shared_perm V (.cons _ ?_)
      have := (split.map fun t => (t.1.length, t.2)).erase (t.1.length, t.2)
      rw [List.map_cons, List.erase_cons_head] at this
      exact this.symm
    rw [List.map_congr_left one, List.map_const', List.sum_replicate_nat]
    rfl

/-- Nothing can be dealt out to teams of a kind that is never complete. -/
theorem shared_none {Bad : List Int → List (Nat × Int) → Prop}
    (nil : ∀ {ts}, Bad [] ts → ∃ t ∈ ts, t ≠ (0, 0)) (skip : ∀ {v V ts}, Bad (v :: V) ts → Bad V ts)
    (place : ∀ {v V ts t}, Bad (v :: V) ts → t ∈ ts → t.1 ≠ 0 → Bad V ((t.1 - 1, t.2 - v) :: ts.erase t)) :
    ∀ {V : List Int} {ts : List (Nat × Int)}, Bad V ts → shared V ts = 0 := by
  intro V
  induction V with
  | nil =>
    intro ts h
    obtain ⟨t, ht, ne⟩ := nil h
    have : (ts.all fun t => decide (t = (0, 0))) = false := List.all_eq_false.mpr ⟨t, ht, by simpa using ne⟩
    rw [shared, this]; rfl
  | cons v V ih =>
    intro ts h
    rw [shared, ih (skip h), Nat.zero_add]
    refine List.sum_eq_zero_iff_forall_eq_nat.mpr fun n hn => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn
    by_cases z : t.1 = 0
    · rw [z, Nat.zero_mul]
    · rw [ih (place h ht z), Nat.mul_zero]

def places (ts : List (Nat × Int)) : Nat := (ts.map (·.1)).sum

theorem places_perm {ts us : List (Nat × Int)} (h : ts.Perm us) : places ts = places us := (h.map _).sum_nat

/-- There are too few values. -/
theorem shared_few {V : List Int} {ts : List (Nat × Int)} (h : V.length < places ts) : shared V ts = 0 := by
  refine shared_none (Bad := fun V ts => V.length < places ts) ?_ ?_ ?_ h
  · intro ts h
    refine Classical.byContradiction fun no => ?_
    have : places ts = 0 := List.sum_eq_zero_iff_forall_eq_nat.mpr fun n hn => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn
      have : t = (0, 0) := Classical.byContradiction fun ne => no ⟨t, ht, ne⟩
      rw [this]
    omega
  · intro v V ts h; simp only [List.length_cons] at h; omega
  · intro v V ts t h ht z
    rw [places_perm (List.perm_cons_erase ht)] at h
    simp only [places, List.map_cons, List.sum_cons, List.length_cons] at h ⊢; omega

/-- A full team needs something else. -/
theorem shared_wrong {V : List Int} {ts : List (Nat × Int)} {z : Int} (h : (0, z) ∈ ts) (ne : z ≠ 0) : shared V ts = 0 := by
  refine shared_none (Bad := fun _ ts => (0, z) ∈ ts) (fun h => ⟨_, h, by simpa using ne⟩) id (fun {_ _ ts t} h _ nz => ?_) h
  have : (0, z) ≠ t := fun e => nz (e ▸ rfl)
  exact .tail _ ((List.mem_erase_of_ne this).mpr h)

/-- No value is less than `m`, and a team needs less than so many of them have. -/
theorem shared_low {m : Int} {V : List Int} (low : ∀ v ∈ V, m ≤ v) {ts : List (Nat × Int)} {t : Nat × Int} (ht : t ∈ ts)
    (h : t.2 < t.1 * m) : shared V ts = 0 := by
  refine shared_none (Bad := fun V ts => (∀ v ∈ V, m ≤ v) ∧ ∃ t ∈ ts, t.2 < t.1 * m) ?_ ?_ ?_ ⟨low, t, ht, h⟩
  · rintro ts ⟨_, t, ht, h⟩; exact ⟨t, ht, fun e => by rw [e] at h; simp at h⟩
  · rintro v V ts ⟨low, h⟩; exact ⟨fun w hw => low w (.tail _ hw), h⟩
  · rintro v V ts u ⟨low, t, ht, h⟩ hu nz
    refine ⟨fun w hw => low w (.tail _ hw), ?_⟩
    by_cases e : t = u
    · subst e
      refine ⟨_, .head _, ?_⟩
      have := low v (.head _)
      obtain ⟨p, s⟩ := t
      cases p with
      | zero => exact absurd rfl nz
      | succ p => simp only [Nat.add_sub_cancel, Int.natCast_add, Int.add_mul] at h ⊢; omega
    · exact ⟨t, .tail _ ((List.mem_erase_of_ne e).mpr ht), h⟩

/-- A team that has all it needs may leave. -/
theorem shared_done : ∀ (V : List Int) (ts : List (Nat × Int)), shared V ((0, 0) :: ts) = shared V ts := by
  intro V
  induction V with
  | nil => intro ts; simp only [shared, List.all_cons, decide_true, Bool.true_and]
  | cons v V ih =>
    intro ts
    simp only [shared, ih, List.map_cons, List.sum_cons, Nat.zero_mul, Nat.zero_add]
    refine congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun t _ => ?_))
    by_cases e : t = (0, 0)
    · rw [e]; simp
    · rw [List.erase_cons_tail fun h => e (eq_of_beq h).symm, shared_perm V (.swap _ _ _), ih]

/-- The open places of a team and what they need. The number says how much more
they need than `m` each, and in its last digit how many they are. -/
def part (w : Nat) (m : Int) (k : Nat) : Nat × Int := (k % w, (k / w : Nat) + (k % w : Nat) * m)

/-- One of the teams receives `n`. A team that is complete leaves, and one that is
full too early ends this. -/
noncomputable def hand (w n : Nat) (more : Classes → Nat) (l : Classes) : Classes → Nat :=
  @List.rec (Nat × Nat) (fun _ => Nat) 0 fun p _ sum =>
    pass sum (Nat.ble (Nat.succ (Nat.mul n w)) p.1)
      (forceNat (Nat.sub p.1 (Nat.succ (Nat.mul n w))) fun k =>
        pass (pass sum (Nat.ble 1 (Nat.mod k w))
            (Nat.add (Nat.mul (Nat.mul p.2 (Nat.mod p.1 w)) (settled (put k (less p.1 l)) more)) sum))
          (Nat.beq k 0) (Nat.add (Nat.mul p.2 (settled (less p.1 l) more)) sum))

theorem hand_cons (w n : Nat) (more : Classes → Nat) (l : Classes) (k copies : Nat) (c : Classes) :
    hand w n more l ((k, copies) :: c) =
      cond (Nat.ble (n * w + 1) k) (cond (Nat.beq (k - (n * w + 1)) 0) (copies * more (less k l) + hand w n more l c)
        (cond (Nat.ble 1 ((k - (n * w + 1)) % w))
          (copies * (k % w) * more (put (k - (n * w + 1)) (less k l)) + hand w n more l c) (hand w n more l c)))
        (hand w n more l c) := by
  show pass (hand w n more l c) (Nat.ble (n * w + 1) k) (forceNat (k - (n * w + 1)) fun a =>
    pass (pass (hand w n more l c) (Nat.ble 1 (a % w)) (copies * (k % w) * settled (put a (less k l)) more + hand w n more l c))
      (Nat.beq a 0) (copies * settled (less k l) more + hand w n more l c)) = _
  simp only [pass_eq, forceNat_eq, settled_eq]

/-- Deal out the values, given as how much they are above `m`. So many of them may stay out. -/
noncomputable def deal (w : Nat) : List Nat → Nat → Classes → Nat :=
  @List.rec Nat (fun _ => Nat → Classes → Nat) (fun _ _ => 1) fun n _ more spare l =>
    Nat.add (@Nat.rec (fun _ => Nat) 0 (fun s _ => more s l) spare) (hand w n (more spare) l l)

theorem deal_eq {w : Nat} (hw : 0 < w) (m : Int) : ∀ (N : List Nat) {spare : Nat} {l : Classes},
    (∀ k ∈ each l, k % w ≠ 0) → N.length = spare + ((each l).map (· % w)).sum →
    deal w N spare l = shared (N.map fun n : Nat => (n : Int) + m) ((each l).map (part w m)) := by
  intro N
  induction N with
  | nil =>
    intro spare l open_ room
    have : each l = [] := by
      cases h : each l with
      | nil => rfl
      | cons k ks =>
        have := open_ k (h ▸ .head _)
        rw [h, List.map_cons, List.sum_cons, List.length_nil] at room
        omega
    rw [this]; rfl
  | cons n N ih =>
    intro spare l open_ room
    generalize hV : (N.map fun n : Nat => (n : Int) + m) = V
    have len : V.length = N.length := by rw [← hV, List.length_map]
    have low : ∀ v ∈ V, m ≤ v := fun v hv => by
      rw [← hV] at hv; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv; omega
    generalize hT : (each l).map (part w m) = T
    have total : places T = ((each l).map (· % w)).sum := by rw [← hT, places, List.map_map]; rfl
    have skip : (@Nat.rec (fun _ => Nat) 0 (fun s _ => deal w N s l) spare) = shared V T := by
      cases spare with
      | zero => exact (shared_few (by rw [List.length_cons] at room; omega)).symm
      | succ s => rw [← hV, ← hT]; exact ih open_ (by rw [List.length_cons] at room; omega)
    rw [List.map_cons, hV, shared]
    show Nat.add (@Nat.rec (fun _ => Nat) 0 (fun s _ => deal w N s l) spare) _ = _
    rw [skip]
    refine congrArg (shared V T + ·) ?_
    generalize hg : (fun t : Nat × Int => t.1 * shared V ((t.1 - 1, t.2 - ((n : Int) + m)) :: T.erase t)) = g
    have go : ∀ c : Classes, (∀ p ∈ c, p ∈ l) →
        hand w n (deal w N spare) l c = (((each c).map (part w m)).map g).sum := by
      intro c
      induction c with
      | nil => intro _; rfl
      | cons p c ic =>
        intro sub
        have rest := ic fun q hq => sub q (.tail _ hq)
        obtain ⟨k, copies⟩ := p
        rw [each, List.map_append, List.map_append, List.sum_append, List.map_replicate, List.map_replicate,
          List.sum_replicate_nat, hand_cons, rest]
        by_cases zero : copies = 0
        · subst zero
          cases Nat.ble (n * w + 1) k <;> cases Nat.beq (k - (n * w + 1)) 0 <;>
            cases Nat.ble 1 ((k - (n * w + 1)) % w) <;> simp
        have here := mem_each (sub _ (.head _)) zero
        have split := each_less k here
        have others : (T.erase (part w m k)).Perm ((each (less k l)).map (part w m)) := by
          have := (split.map (part w m)).erase (part w m k)
          rwa [hT, List.map_cons, List.erase_cons_head] at this
        have some := open_ k here
        have digit := Nat.mod_lt k hw
        have whole := Nat.div_add_mod k w
        have sum := (split.map (· % w)).sum_nat
        rw [List.map_cons, List.sum_cons] at sum
        rw [List.length_cons, sum] at room
        have open' : ∀ a ∈ each (less k l), a % w ≠ 0 := fun a ha => open_ a (split.mem_iff.mpr (.tail _ ha))
        subst hg
        show _ = copies * (k % w * shared V ((k % w - 1, ((k / w : Nat) : Int) + (k % w : Nat) * m - (n + m)) ::
          T.erase (part w m k))) + _
        cases enough : Nat.ble (n * w + 1) k with
        | false =>
          have : ¬n * w + 1 ≤ k := fun h => by rw [Nat.ble_eq_true_of_le h] at enough; cases enough
          have : k / w < n := (Nat.div_lt_iff_lt_mul hw).mpr (by
            rcases Nat.lt_or_ge k (n * w) with h | h
            · exact h
            · have : k = n * w := by omega
              rw [this, Nat.mul_mod_left] at some; exact absurd rfl some)
          rw [Bool.cond_false, shared_low low (.head _) (by
            show _ < ((k % w - 1 : Nat) : Int) * m
            obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero some
            simp only [hr, Nat.succ_eq_add_one, Nat.add_sub_cancel, Int.natCast_add, Int.add_mul]; omega)]
          simp
        | true =>
          have le := Nat.le_of_ble_eq_true enough
          have up : n ≤ k / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
          obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero some
          obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le up
          have now : k - (n * w + 1) = w * q + r := by
            rw [hq, hr, Nat.mul_add, Nat.mul_comm w n] at whole; omega
          have mod : (k - (n * w + 1)) % w = r := by rw [now, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have div : (k - (n * w + 1)) / w = q := by
            rw [now, Nat.mul_add_div hw, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have next : (k % w - 1, ((k / w : Nat) : Int) + (k % w : Nat) * m - (n + m)) = part w m (k - (n * w + 1)) := by
            simp only [part, mod, div, hr, hq, Nat.succ_eq_add_one, Nat.add_sub_cancel, Int.natCast_add, Int.add_mul]
            congr 1; omega
          rw [next, Bool.cond_true]
          generalize ha : k - (n * w + 1) = a at *
          cases full : Nat.beq a 0 with
          | true =>
            have zero := Nat.eq_of_beq_eq_true full
            subst zero
            have : part w m 0 = (0, 0) := by simp [part]
            rw [Nat.zero_mod] at mod
            rw [Bool.cond_true, this, shared_done, shared_perm V others, hr, ← mod, Nat.one_mul, ← hV,
              ih open' (by omega)]
          | false =>
            have more : a ≠ 0 := fun h => by rw [h] at full; cases full
            rw [Bool.cond_false]
            cases left : Nat.ble 1 (a % w) with
            | false =>
              have none : a % w = 0 := by
                cases h : a % w with
                | zero => rfl
                | succ _ => rw [h] at left; cases left
              have : a / w ≠ 0 := fun h => more (by rw [← Nat.div_add_mod a w, h, none, Nat.mul_zero])
              rw [part, none, shared_wrong (.head _) (by generalize a / w = z at *; simpa using this)]
              simp
            | true =>
              have new := each_put a (less k l)
              have some := Nat.le_of_ble_eq_true left
              have := ih (spare := spare) (l := put a (less k l)) (fun b hb => by
                  rcases List.mem_cons.mp (new.mem_iff.mp hb) with e | hb
                  · rw [e]; omega
                  · exact open' b hb)
                (by rw [(new.map _).sum_nat, List.map_cons, List.sum_cons]; omega)
              rw [Bool.cond_true, this, hV, shared_perm V ((new.map (part w m)).trans (others.symm.cons _)), Nat.mul_assoc]
    rw [← hT]
    exact go l fun _ h => h

/-- An equation: the factor of each unknown, and what they add up to. -/
abbrev Line := (Nat → Int) × Int

def Solves (J : List Nat) (x : Point) (a : Line) : Prop := (J.map fun j => a.1 j * x j).sum = a.2

/-- Equations taken so many times and added. -/
def mixed : List Int → List Line → Line
  | c :: cs, a :: as => (fun j => c * a.1 j + (mixed cs as).1 j, c * a.2 + (mixed cs as).2)
  | _, _ => (fun _ => 0, 0)

theorem sum_mul_add (J : List Nat) (c : Int) (f g : Nat → Int) :
    (J.map fun j => c * f j + g j).sum = c * (J.map f).sum + (J.map g).sum := by
  induction J with
  | nil => simp
  | cons j J ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]; omega

theorem sum_zero (J : List Nat) (x : Point) : (J.map fun j => (0 : Int) * x j).sum = 0 := by
  induction J with
  | nil => rfl
  | cons j J ih => rw [List.map_cons, List.sum_cons, ih, Int.zero_mul]; rfl

theorem solves_mixed {J : List Nat} {x : Point} : ∀ {as : List Line}, (∀ a ∈ as, Solves J x a) →
    ∀ cs, Solves J x (mixed cs as) := by
  intro as
  induction as with
  | nil => intro _ cs; cases cs <;> exact sum_zero J x
  | cons a as ih =>
    intro h cs
    cases cs with
    | nil => exact sum_zero J x
    | cons c cs =>
      have one := h a (.head _)
      have rest := ih (fun b hb => h b (.tail _ hb)) cs
      simp only [Solves, mixed, Int.add_mul, Int.mul_assoc] at one rest ⊢
      rw [sum_mul_add J c (fun j => a.1 j * x j), one, rest]

def agree (J : List Nat) (a b : Line) : Bool := J.all (fun j => decide (a.1 j = b.1 j)) && decide (a.2 = b.2)

theorem Solves.agree {J : List Nat} {x : Point} {a b : Line} (h : agree J a b = true) (s : Solves J x a) : Solves J x b := by
  simp only [Values.agree, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have : ∀ j ∈ J, b.1 j * x j = a.1 j * x j := fun j hj => by rw [h.1 j hj]
  rw [Solves, ← h.2, ← s, List.map_congr_left this]

/-- The factor of an unknown in a sum. -/
def factor (j : Nat) : Sum → Int
  | [] => 0
  | (c, .var i) :: ts => cond (Nat.beq i j) c 0 + factor j ts
  | _ :: ts => factor j ts

def simple (J : List Nat) (ts : Sum) : Bool := ts.all fun t => match t.2 with
  | .var i => J.contains i
  | _ => false

theorem sum_at {J : List Nat} (nj : J.Nodup) {i : Nat} (hi : i ∈ J) (c : Int) (x : Point) :
    (J.map fun j => cond (Nat.beq i j) c 0 * x j).sum = c * x i := by
  have split := (List.perm_cons_erase hi).map fun j => cond (Nat.beq i j) c 0 * x j
  have rest : ∀ j ∈ J.erase i, cond (Nat.beq i j) c 0 * x j = 0 * x j := fun j hj => by
    cases e : Nat.beq i j with
    | true => exact absurd (Nat.eq_of_beq_eq_true e ▸ hj) nj.not_mem_erase
    | false => rfl
  rw [sum_perm split, List.map_cons, List.sum_cons, List.map_congr_left rest, sum_zero, Nat.beq_refl]
  simp

theorem value_factor {J : List Nat} (nj : J.Nodup) (x : Point) : ∀ {ts : Sum}, simple J ts = true →
    (J.map fun j => factor j ts * x j).sum = value x ts := by
  intro ts
  induction ts with
  | nil => intro _; exact sum_zero J x
  | cons t ts ih =>
    intro h
    rw [simple, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨c, t⟩ := t
    cases t with
    | var i =>
      have hi : i ∈ J := by simpa using h.1
      simp only [factor, value, Term.eval, Int.add_mul]
      have := sum_mul_add J 1 (fun j => cond (Nat.beq i j) c 0 * x j) fun j => factor j ts * x j
      simp only [Int.one_mul] at this
      rw [this, sum_at nj hi, ih h.2]
    | _ => exact absurd h.1 (by simp)

def Row.line (r : Row) : Line := (fun j => factor j r.rest, -r.sum)

def Team.line (t : Team) : Line := (fun j => cond (t.1.contains j) 1 0, t.2)

theorem Team.line_met {J K : List Nat} {t : Team} (perm : J.Perm (t.1 ++ K)) (nj : J.Nodup) (x : Point) :
    Solves J x (Team.line t) ↔ (t.1.map x).sum = t.2 := by
  have nd := List.nodup_append.mp (perm.nodup_iff.mp nj)
  have own : ∀ j ∈ t.1, (cond (t.1.contains j) 1 0 : Int) * x j = x j := fun j hj => by simp [hj]
  have other : ∀ j ∈ K, (cond (t.1.contains j) 1 0 : Int) * x j = 0 * x j := fun j hj => by
    have : j ∉ t.1 := fun h => nd.2.2 j h j hj rfl
    simp [this]
  rw [Solves, sum_perm (perm.map _), List.map_append, List.sum_append_int]
  simp only [Team.line]
  rw [List.map_congr_left own, List.map_congr_left other, sum_zero, Int.add_zero]

/-- The tests and, if every value is used, their sum. -/
def lines (V : List Int) (whole : Bool) (rows : List Row) : List Line :=
  rows.map Row.line ++ cond whole [(fun _ => 1, V.sum)] []

/-- Both lists are equally long, and entries at the same place go together. -/
def both {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: l, b :: m => p a b && both p l m
  | _, _ => false

theorem both_spec {α β : Type} {p : α → β → Bool} : ∀ {l : List α} {m : List β}, both p l m = true → ∀ a ∈ l, ∃ b, p a b = true := by
  intro l
  induction l with
  | nil => intro _ _ a ha; cases ha
  | cons c l ih =>
    intro m h a ha
    cases m with
    | nil => cases h
    | cons b m =>
      rw [both, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨b, h.1⟩
      · exact ih h.2 a ha

def equation (J : List Nat) (r : Row) : Bool := (match r.rel with | .eq => true | _ => false) && simple J r.rest

/-- The tests say no more and no less than what the teams need: `into` mixes the
tests to a multiple of each team, and `back` mixes the teams to each test. -/
def said (J : List Nat) (V : List Int) (rows : List Row) (ts : List Team) (into : List (Int × List Int))
    (back : List (List Int)) : Bool :=
  rows.all (equation J) &&
  both (fun t p => decide (p.1 ≠ 0) &&
    agree J (mixed p.2 (lines V (Nat.beq J.length V.length) rows)) (mixed [p.1] [Team.line t])) ts into &&
  both (fun r cs => agree J (mixed cs (ts.map Team.line)) (Row.line r)) rows back

theorem Row.line_holds {J : List Nat} (nj : J.Nodup) (x : Point) {r : Row} (h : equation J r = true) :
    r.holds x = true ↔ Solves J x (Row.line r) := by
  obtain ⟨rel, sum, rest⟩ := r
  cases rel with
  | eq =>
    rw [Solves, Row.line, value_factor nj x (by simpa [equation] using h), Row.holds, Rel.holds, decide_eq_true_eq]
    dsimp only; omega
  | _ => cases h

theorem lines_hold {J : List Nat} (nj : J.Nodup) {V : List Int} (nv : V.Nodup) {x : Point} (inV : ∀ j ∈ J, x j ∈ V)
    (nd : (J.map x).Nodup) {rows : List Row} (eq : ∀ r ∈ rows, equation J r = true)
    (h : ∀ r ∈ rows, r.holds x = true) : ∀ a ∈ lines V (Nat.beq J.length V.length) rows, Solves J x a := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    exact (Row.line_holds nj x (eq r hr)).mp (h r hr)
  · cases whole : Nat.beq J.length V.length with
    | false => rw [whole] at ha; cases ha
    | true =>
      rw [whole, Bool.cond_true, List.mem_singleton] at ha
      subst ha
      have all : (J.map x).Perm V := by
        have sub : ∀ v ∈ J.map x, v ∈ V := fun v hv => by obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv; exact inV j hj
        refine (List.perm_ext_iff_of_nodup nd nv).mpr fun v => ⟨sub v, fun hv => ?_⟩
        refine Classical.byContradiction fun out => ?_
        have := List.Nodup.length_le_of_subset nd fun w hw =>
          (List.mem_erase_of_ne (by rintro rfl; exact out hw)).mpr (sub w hw)
        have pos := List.length_pos_of_mem hv
        rw [List.length_map, Nat.eq_of_beq_eq_true whole, List.length_erase_of_mem hv] at this
        omega
      simp only [Solves, Int.one_mul]
      exact sum_perm all

theorem said_met {J : List Nat} (nj : J.Nodup) {V : List Int} (nv : V.Nodup) {rows : List Row} {ts : List Team}
    {into : List (Int × List Int)} {back : List (List Int)} (perm : J.Perm (ts.flatMap (·.1)))
    (h : said J V rows ts into back = true) {x : Point} (inV : ∀ j ∈ J, x j ∈ V) (nd : (J.map x).Nodup) :
    rows.all (Row.holds x) = met ts x := by
  simp only [said, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨eq, into_⟩, back_⟩ := h
  have team : ∀ t ∈ ts, (Solves J x (Team.line t) ↔ (t.1.map x).sum = t.2) := fun t ht =>
    Team.line_met (perm.trans ((List.perm_cons_erase ht).flatMap_right _)) nj x
  rw [Bool.eq_iff_iff, met, List.all_eq_true, List.all_eq_true]
  constructor
  · intro all t ht
    obtain ⟨⟨c, cs⟩, h⟩ := both_spec into_ t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have := (solves_mixed (lines_hold nj nv inV nd eq all) cs).agree h.2
    simp only [Solves, mixed, Int.add_zero] at this
    have times := sum_mul_add J c (fun j => (Team.line t).1 j * x j) fun j => 0 * x j
    rw [sum_zero, Int.add_zero] at times
    simp only [Int.zero_mul, Int.add_zero, ← Int.mul_assoc] at times
    rw [times] at this
    exact decide_eq_true ((team t ht).mp (Int.eq_of_mul_eq_mul_left h.1 this))
  · intro all r hr
    obtain ⟨cs, h⟩ := both_spec back_ r hr
    refine (Row.line_holds nj x (eq r hr)).mpr (.agree h (solves_mixed (fun a ha => ?_) cs))
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    exact (team t ht).mpr (of_decide_eq_true (all t ht))

theorem points_lists {V : List Int} {box : Box} : (∀ c ∈ box, c.2.Perm V) → ∀ f : Point → List Int,
    (points box f).Perm (points ((box.map (·.1)).map fun j => (j, V)) f) := by
  induction box with
  | nil => intro _ f; exact .refl _
  | cons c box ih =>
    intro h f
    exact (flatMap_perm fun v _ => ih (fun c hc => h c (.tail _ hc)) _).trans ((h c (.head _)).flatMap_right _)

/-- Every unknown is drawn from the same list. -/
def drawn (box : Box) (groups : List (List Nat)) (V : List Int) : Bool :=
  decide (box.map (·.1)).Nodup && decide V.Nodup && box.all (fun | (_, d) => d.isPerm V) &&
  groups.any (fun g => g.isPerm (box.map (·.1))) && groups.all fun g => g.isPerm (box.map (·.1))

theorem length_drawn {l : List Int} {box : Box} {groups : List (List Nat)} {tests : List Test} {target : Term}
    (reads : l = outputs box groups tests target) {V : List Int} (h : drawn box groups V = true) :
    l.length = handed (box.map (·.1)) V fun x => (tests.map Test.row).all (Row.holds x) := by
  simp only [drawn, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.isPerm_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨nj, _⟩, lists⟩, g, hg, _⟩, all⟩ := h
  have same : ∀ x, (parted x (kept x [target.eval x] tests) groups).map (fun _ => (0 : Int)) =
      cond (decide ((box.map (·.1)).map x).Nodup && (tests.map Test.row).all (Row.holds x)) [0] [] := by
    intro x
    have nodup : (groups.map (Group.mk 0)).all (fun g => g.Holds x) = decide ((box.map (·.1)).map x).Nodup := by
      rw [Bool.eq_iff_iff, List.all_map, List.all_eq_true, decide_eq_true_eq]
      have each : ∀ g ∈ groups, (Group.Holds x ⟨0, g⟩ ↔ ((box.map (·.1)).map x).Nodup) := fun g hg => by
        rw [← ((all g hg).map x).nodup_iff]; simp [Group.Holds]
      simp only [Function.comp, decide_eq_true_eq]
      exact ⟨fun h => (each g hg).mp (h g hg), fun h g hg => (each g hg).mpr h⟩
    rw [parted_eq, kept_eq, nodup]
    cases decide ((box.map (·.1)).map x).Nodup <;> cases (tests.map Test.row).all (Row.holds x) <;> rfl
  rw [reads, outputs, (points_lists (fun c hc => lists c hc) _).length_eq, handed, ← List.length_map (f := fun _ => (0 : Int)),
    ← points_map]
  simp only [same]

/-- The values, given as how much they are above `m`. -/
def above (m : Int) (N : List Nat) : List Int := N.map fun n : Nat => (n : Int) + m

/-- The number for a team, as `part` reads it. -/
def code (w : Nat) (m : Int) (t : Team) : Nat := (t.2 - t.1.length * m).toNat * w + t.1.length

/-- Each unknown is in one team, and no team needs less than its places have at least. -/
def split (J : List Nat) (w : Nat) (m : Int) (ts : List Team) : Bool :=
  decide (0 < w) && J.isPerm (ts.flatMap (·.1)) &&
  ts.all fun t => decide (t.1 ≠ []) && decide (t.1.length < w) && decide (t.1.length * m ≤ t.2)

/-- The number of draws in which disjoint teams of unknowns have given sums. -/
theorem dealt {l : List Int} {box : Box} {groups : List (List Nat)} {tests : List Test} {target : Term}
    (reads : l = outputs box groups tests target) {m : Int} {w : Nat} {N : List Nat} {ts : List Team}
    {into : List (Int × List Int)} {back : List (List Int)} {n : Nat}
    (h : (drawn box groups (above m N) && split (box.map (·.1)) w m ts && decide (box.length ≤ N.length) &&
      said (box.map (·.1)) (above m N) (tests.map Test.row) ts into back &&
      Nat.beq (deal w N (N.length - box.length) (classes (ts.map (code w m)))) n) = true) : l.length = n := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨draw, splits⟩, room⟩, says⟩, count⟩ := h
  rw [length_drawn reads draw, ← Nat.eq_of_beq_eq_true count]
  simp only [drawn, Bool.and_eq_true, decide_eq_true_eq] at draw
  obtain ⟨⟨⟨⟨nj, nv⟩, -⟩, -⟩, -⟩ := draw
  simp only [split, Bool.and_eq_true, List.isPerm_iff, List.all_eq_true, decide_eq_true_eq] at splits
  obtain ⟨⟨hw, perm⟩, teams⟩ := splits
  generalize hJ : box.map (·.1) = J at *
  have size : box.length = J.length := by rw [← hJ, List.length_map]
  have codes := each_classes (ts.map (code w m))
  have digit : ∀ t ∈ ts, code w m t % w = t.1.length := fun t ht => by
    rw [code, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (teams t ht).1.2]
  have reads_ : ∀ t ∈ ts, part w m (code w m t) = (t.1.length, t.2) := fun t ht => by
    have : code w m t / w = (t.2 - t.1.length * m).toNat := by
      rw [code, Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt (teams t ht).1.2, Nat.zero_add]
    rw [part, digit t ht, this, Int.toNat_of_nonneg (by have := (teams t ht).2; omega)]
    congr 1; omega
  have total : ((each (classes (ts.map (code w m)))).map (· % w)).sum = J.length := by
    rw [(codes.map _).sum_nat, List.map_map, perm.length_eq, List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left digit)
  rw [handed_congr nj (Q := met ts) fun x inV nd => said_met nj nv perm says inV nd, handed_teams nv nj perm]
  rw [deal_eq hw m N (fun k hk => ?_) (by rw [total, size]; omega)]
  · refine shared_perm _ ?_
    refine .trans ?_ (codes.map _).symm
    rw [List.map_map, List.map_congr_left (g := part w m ∘ code w m) fun t ht => (reads_ t ht).symm]
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (codes.mem_iff.mp hk)
    rw [digit t ht]
    exact fun h => (teams t ht).1.1 (List.length_eq_zero_iff.mp h)

/-- Some mix of the tests has only factors that `g` divides, but not what they add up to. -/
theorem undealt {l : List Int} {box : Box} {groups : List (List Nat)} {tests : List Test} {target : Term}
    (reads : l = outputs box groups tests target) {V : List Int} {g : Int} {mix : List Int}
    (h : (drawn box groups V && (tests.map Test.row).all (equation (box.map (·.1))) &&
      let a := mixed mix (lines V (Nat.beq (box.map (·.1)).length V.length) (tests.map Test.row))
      (box.map (·.1)).all (fun j => decide (a.1 j % g = 0)) && decide (a.2 % g ≠ 0)) = true) : l.length = 0 := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨draw, eq⟩, factors, rest⟩ := h
  rw [length_drawn reads draw]
  simp only [drawn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at draw eq factors rest
  obtain ⟨⟨⟨⟨nj, nv⟩, -⟩, -⟩, -⟩ := draw
  generalize box.map (·.1) = J at *
  rw [handed_congr nj (Q := fun _ => false) fun x inV nd => ?_, handed_none nj fun _ _ => rfl]
  refine Bool.eq_false_iff.mpr fun all => rest ?_
  have := solves_mixed (lines_hold nj nv inV nd eq (List.all_eq_true.mp all)) mix
  rw [← this]
  refine Int.emod_eq_zero_of_dvd ?_
  generalize mixed mix (lines V (Nat.beq J.length V.length) (tests.map Test.row)) = a at factors
  clear this eq all inV nd nj nv rest
  induction J with
  | nil => exact Int.dvd_zero g
  | cons j J ih =>
    rw [List.map_cons, List.sum_cons]
    exact Int.dvd_add (Int.dvd_trans (Int.dvd_of_emod_eq_zero (factors j (.head _))) (Int.dvd_mul_right _ _))
      (ih fun i hi => factors i (.tail _ hi))
end Nietslov.Values
