
/-! One range has more values than can be listed. Once the other choices are
made, the question only sees what division by some period leaves of it. So a
few short lists stand for all of the range. -/
namespace Nietslov.Table

/-- So many whole numbers from `lo` on. -/
def span (lo : Int) (n : Nat) : List Int := (List.range n).map fun (k : Nat) => lo + (k : Int)

theorem span_add (lo : Int) (m n : Nat) : span lo (m + n) = span lo m ++ span (lo + m) n := by
  simp only [span, List.range_add, List.map_append, List.map_map]
  congr 1; refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, Int.natCast_add]; omega

theorem span_moved (lo : Int) (p n : Nat) : span (lo + p) n = (span lo n).map (· + (p : Int)) := by
  simp only [span, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply]; omega

/-- What so many copies of the same values give. -/
class Copies {α : Type} (s : Summary α) where
  times : Nat → α → α
  zero : ∀ a, times 0 a = s.none
  succ : ∀ n a, times (n + 1) a = s.join a (times n a)

theorem repeated {α : Type} (s : Summary α) [c : Copies s] {f : Int → α} {p : Nat}
    (cycle : ∀ v, f (v + p) = f v) (lo : Int) (r : Nat) : ∀ q,
    s.over (span lo (q * p + r)) f = s.join (c.times q (s.over (span lo p) f)) (s.over (span lo r) f) := by
  have append : ∀ a b, s.over (a ++ b) f = s.join (s.over a f) (s.over b f) := by
    intro a b
    simp only [s.over_eq]
    induction a with
    | nil => simp [s.none_join]
    | cons v a ih => simp only [List.cons_append, List.foldr_cons, ih, s.join_assoc]
  intro q
  induction q with
  | zero => rw [Nat.zero_mul, Nat.zero_add, c.zero, s.none_join]
  | succ q ih =>
    rw [show (q + 1) * p + r = p + (q * p + r) by rw [Nat.succ_mul]; omega, span_add, append, span_moved]
    have : s.over ((span lo (q * p + r)).map (· + (p : Int))) f = s.over (span lo (q * p + r)) f := by
      simp only [s.over_eq, List.foldr_map, cycle]
    rw [this, ih, c.succ, s.join_assoc]

/-- Is the term a polynomial in this unknown? -/
def Term.smooth (j : Nat) : Term → Bool
  | .num _ | .val _ | .var _ => true
  | .bin op a b =>
    (match op with | .add | .sub | .mul => a.smooth j && b.smooth j | _ => false) || !(a.has j || b.has j)
  | .pow a _ => a.smooth j
  | .look _ a => !a.has j

theorem Term.smooth_spec {j : Nat} {t : Term} (h : t.smooth j = true) (x : Point) (v p : Int) :
    p ∣ t.eval (set x j (v + p)) - t.eval (set x j v) := by
  have still : ∀ {t : Term}, t.has j = false → p ∣ t.eval (set x j (v + p)) - t.eval (set x j v) := by
    intro t h; rw [eval_set h, eval_set h, Int.sub_self]; exact Int.dvd_zero p
  induction t with
  | num | val => exact still rfl
  | var i =>
    simp only [eval, set]
    cases Nat.beq i j <;> simp
    exact ⟨1, by omega⟩
  | pow a k ha =>
    have ha := ha h
    simp only [eval]
    generalize a.eval (set x j (v + p)) = u at ha ⊢
    generalize a.eval (set x j v) = w at ha ⊢
    induction k with
    | zero => simp [Int.pow_zero]
    | succ k ih =>
      rw [Int.pow_succ, Int.pow_succ,
        show u ^ k * u - w ^ k * w = u ^ k * (u - w) + (u ^ k - w ^ k) * w by
          rw [Int.mul_sub, Int.sub_mul]; omega]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_right ha) (Int.dvd_mul_of_dvd_left (ih h))
  | look l a _ => exact still (by simpa [smooth, has] using h)
  | bin op a b ha hb =>
    simp only [smooth, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
    rcases h with h | h
    · cases op with
      | add =>
        simp only [Bool.and_eq_true] at h
        have := Int.dvd_add (ha h.1) (hb h.2)
        simp only [eval, Bin.eval]
        rwa [show ∀ a b c d : Int, a + b - (c + d) = (a - c) + (b - d) by intros; omega]
      | sub =>
        simp only [Bool.and_eq_true] at h
        have := Int.dvd_sub (ha h.1) (hb h.2)
        simp only [eval, Bin.eval]
        rwa [show ∀ a b c d : Int, a - b - (c - d) = (a - c) - (b - d) by intros; omega]
      | mul =>
        simp only [Bool.and_eq_true] at h
        simp only [eval, Bin.eval]
        rw [show ∀ a b c d : Int, a * b - c * d = a * (b - d) + (a - c) * d by
          intro a b c d; rw [Int.mul_sub, Int.sub_mul]; omega]
        exact Int.dvd_add (Int.dvd_mul_of_dvd_right (hb h.2)) (Int.dvd_mul_of_dvd_left (ha h.1))
      | _ => cases h
    · exact still (by simp [has, h])

/-- Does the term stay the same after a step of `p`, when all else is chosen? -/
def Term.turns (j : Nat) (p : Int) : Term → Bool
  | .bin op a b =>
    (match op with | .mod => a.smooth j && !b.has j && decide (Int.emod p (b.eval zero) = 0) | _ => false) ||
      (a.turns j p && b.turns j p)
  | .pow a _ | .look _ a => a.turns j p
  | .var i => !Nat.beq i j
  | .num _ | .val _ => true

theorem Term.turns_spec {j : Nat} {p : Int} {t : Term} (h : t.turns j p = true) (v : Int) :
    t.eval (set zero j (v + p)) = t.eval (set zero j v) := by
  induction t with
  | num | val => rfl
  | var i => simp only [turns, Bool.not_eq_true'] at h; simp [eval, set, h]
  | pow a k ha => simp only [eval, ha h]
  | look l a ha => simp only [eval, ha h]
  | bin op a b ha hb =>
    simp only [turns, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · cases op with
      | mod =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
        obtain ⟨⟨smooth, still⟩, whole⟩ := h
        have d : b.eval zero ∣ p := Int.dvd_of_emod_eq_zero whole
        simp only [eval, Bin.eval, eval_set still]
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
          (Int.emod_eq_zero_of_dvd (Int.dvd_trans d (smooth_spec smooth zero v p)))
      | _ => cases h
    · simp only [eval, ha h.1, hb h.2]

def turning (j : Nat) (p : Int) : Sum → Bool
  | [] => true
  | (_, t) :: ts => t.turns j p && turning j p ts

theorem value_turns {j : Nat} {p : Int} {ts : Sum} (h : turning j p ts = true) (v : Int) :
    value (set zero j (v + p)) ts = value (set zero j v) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [turning, Bool.and_eq_true] at h
    simp only [value, Term.turns_spec h.1, ih h.2]

/-- A period of the term, if it has one. -/
def Term.round (j : Nat) : Term → Nat
  | .bin op a b =>
    cond (match op with | .mod => a.smooth j | _ => false) (b.eval zero).natAbs (Nat.lcm (a.round j) (b.round j))
  | .pow a _ | .look _ a => a.round j
  | _ => 1

def round (j : Nat) : Sum → Nat → Nat
  | [], p => p
  | (_, t) :: ts, p => round j ts (cond (t.has j) (Nat.lcm (t.round j) p) p)

/-- The long range is the last choice. One round of it stands for all others. If
some part of the question sees more than remainders, nothing is gained. -/
noncomputable def turned {α : Type} (s : Summary α) [c : Copies s] (slow : Rest plain α) (j : Nat) (lo : Int)
    (n : Nat) (rows : List Row) (base : Int) (gain : Sum) (quick : List Int → α) : α :=
  forceNat (round j gain (rows.foldr (fun r p => round j r.rest p) 1)) fun p =>
    pass (slow [] rows () base gain) (rows.all (fun r => turning j p r.rest) && turning j p gain)
      (s.join (c.times (n / p) (quick (span lo p))) (quick (span lo (n % p))))

noncomputable def rounds {α : Type} (s : Summary α) [Copies s] (slow : Rest plain α) (j : Nat) (lo : Int)
    (n : Nat) : Rest plain α := fun groups rows more base gain =>
  pass (slow groups rows more base gain) groups.isEmpty
    (turned s slow j lo n rows base gain fun d => ways plain s (done plain s) [(j, d)] [] [] rows () base gain)

/-- The same without a gain: every value on its own. -/
noncomputable def each {α : Type} (s : Summary α) (tail : Box) : Rest plain α :=
  fun groups rows more base gain => s.of (points tail (body plain groups rows more base gain))

theorem rounds_end {α : Type} (s : Summary α) [c : Copies s] (j : Nat) (lo : Int) (n : Nat) :
    Ends plain s (rounds s (each s [(j, span lo n)]) j lo n) [(j, span lo n)] := by
  intro groups _ rows more _ base gain
  show each s [(j, span lo n)] groups rows more base gain = _
  rw [rounds, pass_eq]
  cases h : groups.isEmpty with
  | false => rfl
  | true =>
    obtain rfl := List.isEmpty_iff.mp h
    rw [Bool.cond_true, turned, forceNat_eq]
    generalize round j gain _ = p
    rw [pass_eq]
    cases h : rows.all (fun r => turning j p r.rest) && turning j p gain with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨hr, hg⟩ := h
      let once : Int → α := fun v => s.of (body plain [] rows () base gain (set zero j v))
      have list : ∀ d, s.of (points [(j, d)] (body plain [] rows () base gain)) = s.over d once := fun d => by
        rw [points, s.of_flatMap]; rfl
      have quick : ∀ d, ways plain s (done plain s) [(j, d)] [] [] rows () base gain = s.over d once := fun d => by
        have := of_points plain s (ends plain s) [(j, d)] (by simp) (seen := 0) (later := []) rfl [] nofun rows ()
          trivial base gain
        rw [List.flatten_nil, List.append_nil, List.append_nil, list] at this
        exact this.symm
      have cycle : ∀ v, once (v + p) = once v := fun v => by
        have : rows.all (Row.holds (set zero j (v + p))) = rows.all (Row.holds (set zero j v)) := by
          rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
          exact forall_congr' fun r => forall_congr' fun m => by simp only [Row.holds, value_turns (hr r m)]
        simp only [once, body, List.all_nil, this, value_turns hg]; rfl
      have := repeated s cycle lo (n % p) (n / p)
      rw [Nat.div_add_mod' n p] at this
      simp only [Bool.cond_true, quick]
      exact (list _).trans this

instance : Copies counting where
  times := Nat.mul
  zero := Nat.zero_mul
  succ n a := (Nat.succ_mul n a).trans (Nat.add_comm _ _)

instance : Copies summing where
  times n a := (Nat.mul n a.1, Int.mul (Int.ofNat n) a.2)
  zero a := Prod.ext (Nat.zero_mul _) (Int.zero_mul _)
  succ n a := Prod.ext ((Nat.succ_mul n a.1).trans (Nat.add_comm _ _)) (by
    show ((n + 1 : Nat) : Int) * a.2 = a.2 + (n : Int) * a.2
    rw [Int.natCast_succ, Int.add_mul]; omega)

noncomputable instance (up : Bool) : Copies (extreme up) where
  times n a := @Nat.rec (fun _ => Option Int) none (fun _ _ => a) n
  zero _ := rfl
  succ n a := by
    show a = better up a _
    cases n <;> cases a <;> try rfl
    simp only [better_some, Option.some.injEq]; cases up <;> simp

/-- The other choices in some order, and then the long range. -/
def reorders_but (before after order : Box) (j : Nat) (deal : List Nat) (groups : List (List Nat))
    (tests : List Test) : Bool :=
  (before ++ after).isPerm order && decide (j :: (before ++ after).map (·.1)).Nodup && ready order deal groups tests

/-- `quick` is the table of the question. It must not depend on what a slow way gives. -/
theorem long_table {α : Type} (s : Summary α) [Copies s] {l : List Int} {before after order : Box}
    {j : Nat} {lo : Int} {n : Nat} {deal : List Nat} {groups : List (List Nat)} {tests : List Test}
    {target : Term} (reads : l = outputs (before ++ (j, span lo n) :: after) groups tests target)
    (h : reorders_but before after order j deal groups tests = true) {quick : Rest plain α → α}
    (steps : ∀ slow, entry plain s (rounds s slow j lo n) order deal groups tests () target = quick slow) :
    s.of l = quick (each s [(j, span lo n)]) := by
  simp only [reorders_but, Bool.and_eq_true, List.isPerm_iff, decide_eq_true_eq] at h
  have perm : (before ++ (j, span lo n) :: after).Perm (order ++ [(j, span lo n)]) :=
    List.perm_middle.trans (((h.1.1.cons _).trans (List.perm_append_comm (l₁ := [_]))))
  rw [reads, ← steps]
  exact table_to plain s (rounds_end s j lo n) perm
    ((List.perm_middle.map _).nodup_iff.mpr h.1.2) h.2 (more := ()) trivial target

end Nietslov.Table
