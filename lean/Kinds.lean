/-! Choices that a declared change turns into each other are of the same kind.
A search tree holds every allowed choice, its kind and how far it is from the
choice that stands for the kind. The kernel checks that no change leaves a kind
and that some change always leads closer. -/
namespace Nietslov.Table

/-- For each unknown the old choice that it takes over, and what becomes of its value. -/
abbrev Change := List (Nat × List (Int × Int))

/-- What stands next to `v`, or `v` itself. -/
def renamed (v : Int) : List (Int × Int) → Int
  | [] => v
  | (a, b) :: l => if v = a then b else renamed v l

def turn (c : Change) (x : List Int) : List Int := c.map fun p => renamed (nth x p.1) p.2

/-- The least equivalence that joins every allowed choice with what a change makes of it. -/
inductive Alike (changes : List Change) (all : List (List Int)) : List Int → List Int → Prop
  | same {x} : Alike changes all x x
  | turn {x c} : x ∈ all → c ∈ changes → Alike changes all x (turn c x)
  | back {x y} : Alike changes all x y → Alike changes all y x
  | trans {x y z} : Alike changes all x y → Alike changes all y z → Alike changes all x z

/-- No change breaks a condition, and `n` choices stand for one kind each. -/
def Kinds (changes : List Change) (all : List (List Int)) (n : Nat) : Prop :=
  (∀ x ∈ all, ∀ c ∈ changes, turn c x ∈ all) ∧
  ∃ each : List (List Int), each.length = n ∧ (∀ x ∈ each, x ∈ all) ∧
    (∀ x ∈ all, ∃ y ∈ each, Alike changes all x y) ∧ each.Pairwise fun x y => ¬ Alike changes all x y

/-- All values from the first number on, as many as the second says. -/
abbrev Digits := List (Int × Nat)

/-- The number of a choice. -/
def number : Digits → List Int → Int
  | (low, size) :: ds, v :: x => (v - low) + size * number ds x
  | _, _ => 0

/-- The same with natural numbers, if the choice has the right values. -/
def Digits.read : Digits → List Int → Option Nat
  | [], [] => some 0
  | (low, size) :: ds, v :: x =>
    match v - low, Digits.read ds x with
    | .ofNat a, some n => if a < size then some (a + size * n) else none
    | _, _ => none
  | _, _ => none

def Digits.write : Digits → Nat → List Int
  | [], _ => []
  | (low, size) :: ds, n => (low + (n % size : Nat)) :: write ds (n / size)

theorem Digits.write_read : ∀ {ds : Digits} {x : List Int} {n : Nat}, ds.read x = some n → ds.write n = x := by
  intro ds
  induction ds with
  | nil => intro x n h; cases x with
    | nil => rfl
    | cons => cases h
  | cons d ds ih =>
    obtain ⟨low, size⟩ := d
    intro x n h
    cases x with
    | nil => cases h
    | cons v x =>
      simp only [read] at h
      split at h
      · rename_i a m hv hr
        split at h
        · rename_i lt
          cases h
          have : (a + size * m) % size = a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
          have : (a + size * m) / size = m := by
            rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt lt, Nat.zero_add]
          have : v - low = (a : Int) := hv
          simp only [write, *, ih hr]; congr 1; omega
        · cases h
      · cases h

theorem Digits.read_number : ∀ {ds : Digits} {x : List Int} {n : Nat}, ds.read x = some n → number ds x = n := by
  intro ds
  induction ds with
  | nil => intro x n h; cases x with
    | nil => cases h; rfl
    | cons => cases h
  | cons d ds ih =>
    obtain ⟨low, size⟩ := d
    intro x n h
    cases x with
    | nil => cases h
    | cons v x =>
      simp only [read] at h
      split at h
      · rename_i a m hv hr
        split at h
        · cases h
          have : v - low = (a : Int) := hv
          simp only [number, ih hr, this]; simp
        · cases h
      · cases h

/-- Choices by number. `far` is 0 for the one that stands for its kind. -/
inductive Tree where
  | leaf
  | node (left : Tree) (number kind far : Nat) (right : Tree)

/-- The kind of a choice and how far it is. -/
noncomputable def Tree.find (n : Nat) (t : Tree) : Option (Nat × Nat) :=
  @Tree.rec (fun _ => Option (Nat × Nat)) none (fun _ m k f _ left right =>
    @Bool.rec (fun _ => Option (Nat × Nat)) (@Bool.rec (fun _ => Option (Nat × Nat)) left (some (k, f)) (Nat.beq m n))
      right (Nat.ble (Nat.succ m) n)) t

noncomputable def Tree.size (t : Tree) : Nat :=
  @Tree.rec (fun _ => Nat) 0 (fun _ _ _ _ _ left right => Nat.succ (Nat.add left right)) t

noncomputable def Tree.all (p : Nat → Nat → Nat → Bool) (t : Tree) : Bool :=
  @Tree.rec (fun _ => Bool) true (fun _ m k f _ left right => p m k f && (left && right)) t

/-- The numbers in the tree. -/
def Tree.numbers : Tree → List Nat
  | .leaf => []
  | .node l m _ _ r => m :: (l.numbers ++ r.numbers)

theorem Tree.length_numbers (t : Tree) : t.numbers.length = t.size := by
  induction t with
  | leaf => rfl
  | node l m k f r hl hr => simp only [numbers, List.length_cons, List.length_append, hl, hr]; rfl

theorem Tree.find_node (n m k f : Nat) (l r : Tree) : (node l m k f r).find n =
    if m < n then r.find n else if m = n then some (k, f) else l.find n := by
  show @Bool.rec _ _ _ _ = _
  by_cases h : m < n
  · rw [ite_eq_left h, Nat.ble_eq_true_of_le h]; rfl
  · have : Nat.ble m.succ n = false := Bool.eq_false_iff.mpr fun e => h (Nat.le_of_ble_eq_true e)
    rw [ite_eq_right h, this]
    by_cases e : m = n
    · subst e; rw [ite_eq_left rfl, Nat.beq_refl]
    · have : Nat.beq m n = false := Bool.eq_false_iff.mpr fun h => e (Nat.eq_of_beq_eq_true h)
      rw [ite_eq_right e, this]; rfl

theorem Tree.all_find {p : Nat → Nat → Nat → Bool} {t : Tree} {n k f : Nat} (h : t.all p = true)
    (e : t.find n = some (k, f)) : p n k f = true ∧ n ∈ t.numbers := by
  induction t with
  | leaf => cases e
  | node l m k' f' r hl hr =>
    have h : (p m k' f' && (l.all p && r.all p)) = true := h
    simp only [Bool.and_eq_true] at h
    rw [find_node] at e
    simp only [numbers, List.mem_cons, List.mem_append]
    split at e
    · exact ⟨(hr h.2.2 e).1, .inr (.inr (hr h.2.2 e).2)⟩
    · split at e
      · rename_i eq; cases e; subst eq; exact ⟨h.1, .inl rfl⟩
      · exact ⟨(hl h.2.1 e).1, .inr (.inl (hl h.2.1 e).2)⟩

/-- Does every change keep the kind `k`? Does one of them lead closer than `f`? -/
noncomputable def stays (ds : Digits) (t : Tree) (x : List Int) (k f : Nat) : List Change → Bool → Bool
  | [], near => near
  | c :: cs, near =>
    match ds.read (turn c x) with
    | none => false
    | some m => match t.find m with
      | none => false
      | some (k', f') => Nat.beq k' k && stays ds t x k f cs (near || Nat.ble (Nat.succ f') f)

theorem stays_spec {ds : Digits} {t : Tree} {x : List Int} {k f : Nat} : ∀ {cs : List Change} {near : Bool},
    stays ds t x k f cs near = true →
      (∀ c ∈ cs, ∃ m g, ds.read (turn c x) = some m ∧ t.find m = some (k, g)) ∧
      (near = true ∨ ∃ c ∈ cs, ∃ m g, ds.read (turn c x) = some m ∧ t.find m = some (k, g) ∧ g < f) := by
  intro cs
  induction cs with
  | nil => intro near h; exact ⟨nofun, .inl h⟩
  | cons c cs ih =>
    intro near h
    simp only [stays] at h
    split at h
    · cases h
    rename_i m hm
    split at h
    · cases h
    rename_i k' f' hf
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, h⟩ := h
    have ⟨all, near⟩ := ih h
    refine ⟨fun d hd => ?_, ?_⟩
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨m, f', hm, hf⟩
      · exact all d hd
    · rcases near with near | ⟨d, hd, near⟩
      · rcases Bool.or_eq_true_iff.mp near with near | near
        · exact .inl near
        · exact .inr ⟨c, .head _, m, f', hm, hf, Nat.le_of_ble_eq_true near⟩
      · exact .inr ⟨d, .tail _ hd, near⟩


/-- Does every output pass a test? The number is where the rest of a sum starts. -/
noncomputable def every (q : Int → Bool) : Summary (Int → Bool) where
  none _ := true
  one z o := q (plus o z)
  join f g o := @Bool.rec (fun _ => Bool) false (g o) (f o)
  shift z f o := force (plus o z) f
  over d f o := @List.rec Int (fun _ => Bool) true (fun v _ rest => @Bool.rec (fun _ => Bool) false rest (f v o)) d
  over_eq d f := by
    funext o
    induction d with
    | nil => rfl
    | cons v d ih => simp only [List.foldr_cons, ← ih]
  none_join _ := rfl
  join_comm f g := by funext o; cases f o <;> cases g o <;> rfl
  join_assoc f g h := by
    have : ∀ a b c : Bool, @Bool.rec (fun _ => Bool) false c (@Bool.rec (fun _ => Bool) false b a) =
        @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false c b) a := by
      intro a b c; cases a <;> rfl
    funext o; exact this (f o) (g o) (h o)
  shift_none z := by funext o; exact force_eq _ _
  shift_one z a := by funext o; simp only [force_eq, plus_eq, Int.add_assoc]
  shift_join z f g := by funext o; simp only [force_eq]

theorem of_every {q : Int → Bool} {l : List Int} (h : (every q).of l 0 = true) : ∀ z ∈ l, q z = true := by
  induction l with
  | nil => nofun
  | cons a l ih =>
    have h : @Bool.rec (fun _ => Bool) false ((every q).of l 0) (q (plus 0 a)) = true := h
    rw [plus_eq, Int.zero_add] at h
    intro z hz
    cases e : q a with
    | false => rw [e] at h; cases h
    | true =>
      rw [e] at h
      rcases List.mem_cons.mp hz with rfl | hz
      · exact e
      · exact ih h z hz

theorem points_fit {β : Type} {box : Box} : (box.map (·.1)).Nodup → ∀ {f : Point → List β} {b : β},
    b ∈ points box f → ∃ x, Fits box x ∧ b ∈ f x := by
  induction box with
  | nil => intro _ f b h; exact ⟨zero, nofun, h⟩
  | cons c box ih =>
    obtain ⟨j, d⟩ := c
    intro nd f b h
    simp only [List.map_cons, List.nodup_cons] at nd
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
    obtain ⟨x, fit, h⟩ := ih nd.2 h
    refine ⟨_, fun c hc => ?_, h⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · simpa [set] using hv
    · cases hj : Nat.beq c.1 j with
      | true => exact absurd (List.mem_map_of_mem hc) (Nat.eq_of_beq_eq_true hj ▸ nd.1)
      | false => simpa [set, hj] using fit c hc

/-- Nothing is listed twice if every item tells the choices that led to it. -/
theorem points_nodup {β : Type} {box : Box} : (box.map (·.1)).Nodup → (∀ c ∈ box, c.2.Nodup) →
    ∀ {f : Point → List β}, (∀ x, (f x).Nodup) →
      (∀ x y b, b ∈ f x → b ∈ f y → ∀ c ∈ box, x c.1 = y c.1) → (points box f).Nodup := by
  induction box with
  | nil => intro _ _ f one _; exact one zero
  | cons c box ih =>
    obtain ⟨j, d⟩ := c
    intro nd nodup f one tells
    simp only [List.map_cons, List.nodup_cons] at nd
    refine List.pairwise_flatMap.mpr ⟨fun v _ => ih nd.2 (fun c hc => nodup c (.tail _ hc)) (fun x => one _)
      fun x y b hx hy c hc => ?_, (nodup _ (.head _)).imp fun {v w} ne b hb b' hb' => ?_⟩
    · have := tells _ _ b hx hy c (.tail _ hc)
      have ne : Nat.beq c.1 j = false := by
        cases hj : Nat.beq c.1 j with
        | true => exact absurd (List.mem_map_of_mem hc) (Nat.eq_of_beq_eq_true hj ▸ nd.1)
        | false => rfl
      simpa [set, ne] using this
    · rintro rfl
      obtain ⟨x, _, hx⟩ := points_fit nd.2 hb
      obtain ⟨y, _, hy⟩ := points_fit nd.2 hb'
      exact ne (by simpa [set] using tells _ _ b hx hy _ (.head _))

/-- The choices in the order in which the question lists them. -/
def row (box : Box) (x : Point) : List Int := box.map fun c => x c.1

/-- Every value of the box has a digit, and the box lists no value twice. -/
def suits : Digits → Box → Bool
  | [], [] => true
  | (low, size) :: ds, (_, d) :: box => decide d.Nodup && d.all (fun v => decide (low ≤ v) && decide (v < low + size)) &&
      suits ds box
  | _, _ => false

theorem suits_spec : ∀ {ds : Digits} {box : Box}, suits ds box = true →
    (∀ c ∈ box, c.2.Nodup) ∧ ∀ x, Fits box x → ∃ n, ds.read (row box x) = some n := by
  intro ds
  induction ds with
  | nil => intro box h; cases box with
    | nil => exact ⟨nofun, fun _ _ => ⟨0, rfl⟩⟩
    | cons => cases h
  | cons c ds ih =>
    obtain ⟨low, size⟩ := c
    intro box h
    cases box with
    | nil => cases h
    | cons c box =>
      obtain ⟨j, d⟩ := c
      simp only [suits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      have ⟨nodup, reads⟩ := ih h.2
      refine ⟨fun c hc => ?_, fun x fit => ?_⟩
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact h.1.1
        · exact nodup c hc
      · obtain ⟨n, hn⟩ := reads x fun c hc => fit c (.tail _ hc)
        have ⟨ge, lt⟩ := h.1.2 (x j) (fit _ (.head _))
        refine ⟨(x j - low).toNat + size * n, ?_⟩
        have e : x j - low = Int.ofNat (x j - low).toNat := by simp; omega
        show (match x j - low, Digits.read ds (row box x) with
          | .ofNat a, some n => if a < size then some (a + size * n) else none | _, _ => none) = _
        rw [hn]; split
        · rename_i a m ha hm; cases hm
          have : a < size := by have : x j - low = (a : Int) := ha; omega
          rw [ite_eq_left this, ha]; simp
        · rename_i no; exact absurd rfl (no _ _ e)


/-- Is `n` the entry at place `k`? -/
def isAt (n : Nat) : List Nat → Nat → Bool
  | [], _ => false
  | m :: _, 0 => Nat.beq m n
  | _ :: l, k + 1 => isAt n l k

theorem isAt_eq {n : Nat} : ∀ {l : List Nat} {k : Nat}, isAt n l k = true → l[k]? = some n := by
  intro l
  induction l with
  | nil => intro k h; cases h
  | cons m l ih =>
    intro k h
    cases k with
    | zero => exact congrArg some (Nat.eq_of_beq_eq_true h)
    | succ k => exact ih h

/-- Do these numbers stand for the kinds `k`, `k + 1` and so on? -/
noncomputable def stand (t : Tree) : Nat → List Nat → Bool
  | _, [] => true
  | k, n :: ns => match t.find n with
    | some (k', _) => Nat.beq k' k && stand t (Nat.succ k) ns
    | none => false

theorem stand_spec {t : Tree} : ∀ {l : List Nat} {k : Nat}, stand t k l = true →
    ∀ i n, l[i]? = some n → ∃ f, t.find n = some (k + i, f) := by
  intro l
  induction l with
  | nil => intro k _ i n h; cases h
  | cons m l ih =>
    intro k h i n hn
    simp only [stand] at h
    split at h
    · rename_i k' f hf
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨rfl, h⟩ := h
      cases i with
      | zero => cases hn; exact ⟨f, hf⟩
      | succ i => obtain ⟨f, hf⟩ := ih h i n hn; exact ⟨f, by rw [hf]; congr 2; omega⟩
    · cases h

noncomputable def Tree.has (t : Tree) (z : Int) : Bool :=
  @Int.rec (fun _ => Bool) (fun n => (t.find n).isSome) (fun _ => false) z

/-- Some choices pass as they are and leave nothing else. -/
def Passes (keep : ∀ β : Type, Point → List β → List β) : Prop :=
  ∃ q : Point → Bool, ∀ β x l, keep β x l = cond (q x) l []

theorem passes (groups : List (List Nat)) (tests : List Test) :
    Passes fun _ x l => parted x (kept x l tests) groups :=
  ⟨fun x => (groups.map (Group.mk 0)).all (fun g => g.Holds x) && (tests.map Test.row).all (Row.holds x),
    fun _ x l => by
      simp only [kept_eq, parted_eq]
      cases (groups.map (Group.mk 0)).all (fun g => g.Holds x) <;> rfl⟩

/-- The number of a choice as an expression. -/
def coded : Digits → Box → Term
  | (low, size) :: ds, (j, _) :: box =>
    .bin .add (.bin .sub (.var j) (.num low)) (.bin .mul (.num size) (coded ds box))
  | _, _ => .num 0

theorem coded_eval (x : Point) : ∀ (ds : Digits) (box : Box), (coded ds box).eval x = number ds (row box x) := by
  intro ds
  induction ds with
  | nil => intro box; cases box <;> rfl
  | cons c ds ih =>
    intro box
    cases box with
    | nil => rfl
    | cons b box =>
      show (x b.1 - c.1) + (c.2 : Int) * (coded ds box).eval x = _
      rw [ih]; rfl

theorem map_cond {β γ : Type} (g : β → γ) (b : Bool) (l : List β) : (cond b l []).map g = cond b (l.map g) [] := by
  cases b <;> rfl

theorem numbers {keep : ∀ β : Type, Point → List β → List β} (pass : Passes keep) {box : Box} {ds : Digits}
    {all : List (List Int)} (reads : all = points box fun x => keep _ x [row box x]) :
    all.map (number ds) = points box fun x => keep _ x [(coded ds box).eval x] := by
  obtain ⟨q, pass⟩ := pass
  rw [reads, ← points_map]
  congr 1; funext x
  simp only [pass, map_cond, List.map_cons, List.map_nil, coded_eval]

/-- What the kernel checks of the tree. -/
noncomputable def sorted (changes : List Change) (box : Box) (ds : Digits) (t : Tree) (each : List Nat) : Bool :=
  suits ds box && decide (box.map (·.1)).Nodup && stand t 0 each &&
    t.all fun n k f => stays ds t (ds.write n) k f changes (Nat.beq f 0 && isAt n each k)

theorem kinds {keep : ∀ β : Type, Point → List β → List β} (pass : Passes keep) {changes : List Change} {box : Box}
    {ds : Digits} {t : Tree} {each : List Nat} {all : List (List Int)}
    (reads : all = points box fun x => keep _ x [row box x])
    (size : (all.map (number ds)).length = t.size) (found : (every t.has).of (all.map (number ds)) 0 = true)
    (h : sorted changes box ds t each = true) {n : Nat} (length : each.length = n) : Kinds changes all n := by
  subst length
  obtain ⟨q, pass⟩ := pass
  have lists : all = points box fun x => cond (q x) [row box x] [] := by simp only [reads, pass]
  simp only [sorted, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨suit, nd⟩, standing⟩, checked⟩ := h
  have ⟨nodup, fits⟩ := suits_spec suit
  have mem : ∀ {x b}, b ∈ cond (q x) [row box x] [] → b = row box x := fun {x b} h => by
    cases e : q x <;> rw [e] at h
    · cases h
    · exact List.mem_singleton.mp h
  -- Every allowed choice has a number, and the tree holds it.
  have reads : ∀ x ∈ all, ∃ n, ds.read x = some n ∧ ∃ k f, t.find n = some (k, f) := fun x hx => by
    obtain ⟨p, fit, hp⟩ := points_fit nd (lists ▸ hx)
    obtain ⟨n, hn⟩ := fits p fit
    rw [mem hp]
    have := of_every found _ (List.mem_map_of_mem hx)
    rw [mem hp, Digits.read_number hn] at this
    obtain ⟨⟨k, f⟩, e⟩ := Option.isSome_iff_exists.mp this
    exact ⟨n, hn, k, f, e⟩
  -- The tree holds no more than these.
  have once : all.Nodup := by
    rw [lists]
    refine points_nodup nd nodup (fun x => ?_) fun x y b hx hy c hc => ?_
    · cases q x <;> simp
    · have : row box x = row box y := (mem hx).symm.trans (mem hy)
      exact List.map_eq_map_iff.mp this c hc
  have holds : ∀ n ∈ t.numbers, ds.write n ∈ all ∧ ds.read (ds.write n) = some n := by
    let code := fun x => (ds.read x).getD 0
    have back : ∀ x ∈ all, ds.write (code x) = x := fun x hx => by
      obtain ⟨n, hn, _⟩ := reads x hx
      show ds.write ((ds.read x).getD 0) = x
      rw [hn]; exact Digits.write_read hn
    have nd : (all.map code).Nodup := List.pairwise_map.mpr (once.imp_of_mem fun hx hy ne e =>
      ne (by rw [← back _ hx, ← back _ hy, e]))
    have sub : all.map code ⊆ t.numbers := fun n hn => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
      obtain ⟨n, hn, k, f, e⟩ := reads x hx
      show (ds.read x).getD 0 ∈ _
      rw [hn]; exact (Tree.all_find checked e).2
    intro n hn
    have : n ∈ all.map code := Classical.byContradiction fun no => by
      have := (List.nodup_cons.mpr ⟨no, nd⟩).length_le_of_subset
        (l₂ := t.numbers) fun m hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hn
          · exact sub hm
      rw [t.length_numbers, ← size, List.length_map, List.length_cons, List.length_map] at this
      omega
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp this
    rw [back x hx]; refine ⟨hx, ?_⟩
    obtain ⟨n, hn, _⟩ := reads x hx
    show _ = some ((ds.read x).getD 0)
    rw [hn]; rfl
  have checks : ∀ x ∈ all, ∀ n k f, ds.read x = some n → t.find n = some (k, f) →
      stays ds t x k f changes (Nat.beq f 0 && isAt n each k) = true := fun x hx n k f hn hf => by
    have := (Tree.all_find checked hf).1
    rwa [Digits.write_read hn] at this
  have closed : ∀ x ∈ all, ∀ c ∈ changes, turn c x ∈ all := fun x hx c hc => by
    obtain ⟨n, hn, k, f, hf⟩ := reads x hx
    obtain ⟨m, g, hm, hg⟩ := (stays_spec (checks x hx n k f hn hf)).1 c hc
    exact Digits.write_read hm ▸ (holds m (Tree.all_find checked hg).2).1
  -- The kind of a choice, and that it never changes.
  let kind := fun x => ((ds.read x).bind t.find).map (·.1)
  have same : ∀ x y, Alike changes all x y → kind x = kind y := fun x y h => by
    induction h with
    | same => rfl
    | turn hx hc =>
      obtain ⟨n, hn, k, f, hf⟩ := reads _ hx
      obtain ⟨m, g, hm, hg⟩ := (stays_spec (checks _ hx n k f hn hf)).1 _ hc
      show ((ds.read _).bind t.find).map _ = ((ds.read _).bind t.find).map _
      rw [hn, hm]; simp [hf, hg]
    | back _ ih => exact ih.symm
    | trans _ _ h h' => exact h.trans h'
  have stands : ∀ i n, each[i]? = some n → n ∈ t.numbers ∧ kind (ds.write n) = some i := fun i n h => by
    obtain ⟨f, hf⟩ := stand_spec standing i n h
    have hn := (Tree.all_find checked hf).2
    refine ⟨hn, ?_⟩
    show ((ds.read _).bind t.find).map _ = _
    rw [(holds n hn).2]; simp [hf]
  refine ⟨closed, each.map ds.write, by simp, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hn
    exact (holds n (stands i n hi).1).1
  · obtain ⟨n, hn, k, f, hf⟩ := reads x hx
    induction f using Nat.strongRecOn generalizing x n with
    | ind f ih =>
      have near := (stays_spec (checks x hx n k f hn hf)).2
      rcases near with near | ⟨c, hc, m, g, hm, hg, lt⟩
      · simp only [Bool.and_eq_true] at near
        have at_k := isAt_eq near.2
        exact ⟨x, List.mem_map.mpr ⟨n, List.mem_of_getElem? at_k, Digits.write_read hn⟩, .same⟩
      · obtain ⟨y, hy, alike⟩ := ih g lt _ (closed x hx c hc) m hm hg
        exact ⟨y, hy, .trans (.turn hx hc) alike⟩
  · refine List.pairwise_map.mpr (List.pairwise_iff_getElem.mpr fun i j hi hj lt alike => ?_)
    have a := (stands i _ (List.getElem?_eq_getElem hi)).2
    have b := (stands j _ (List.getElem?_eq_getElem hj)).2
    rw [same _ _ alike, b] at a
    cases a; omega

end Nietslov.Table
