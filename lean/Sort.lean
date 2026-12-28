
/- Unknowns that can change places. If rows and objective stay the same when
neighbours in a list do so, then the unknowns of the list may ascend. -/
namespace Nietslov.Squares
open Lean.Grind Lean.Grind.CommRing

def other (a b i : Nat) : Nat := cond (Nat.beq i a) b (cond (Nat.beq i b) a i)
def Tree.swap (a b : Nat) : Tree → Tree
  | .num n => .num n
  | .var i => .var (other a b i)
  | .add p q => .add (p.swap a b) (q.swap a b)
  | .sub p q => .sub (p.swap a b) (q.swap a b)
  | .mul p q => .mul (p.swap a b) (q.swap a b)
  | .over p n => .over (p.swap a b) n
  | .pow p k => .pow (p.swap a b) k

/-- Whether each of these rows becomes the one with this number, or minus it if it is zero. -/
noncomputable def moved (B a b : Nat) (sign : Bool) (rows : List Tree) : List Tree → List Nat → Bool
  | t :: l, k :: m => Nat.blt k rows.length && (equal B (t.swap a b).whole (rows.getD k (.num 0)).whole ||
      (sign && equal B (Tree.sub (.num 0) (t.swap a b)).whole (rows.getD k (.num 0)).whole)) && moved B a b sign rows l m
  | [], _ => true
  | _ :: _, [] => false

noncomputable def trades (B : Nat) (least strict zero : List Tree) (p : Tree) : List Nat → List (List Nat × List Nat × List Nat) → Bool
  | a :: b :: l, (i, j, k) :: m => moved B a b false least least i && moved B a b false strict strict j && moved B a b true zero zero k &&
      equal B (p.swap a b).whole p.whole && !(b :: l).contains a && trades B least strict zero p (b :: l) m
  | _ :: _ :: _, [] => false
  | _, _ => true

section
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Lean.Grind.Field K]

theorem swap_val (a b : Nat) (x : Nat → K) : (t : Tree) → (t.swap a b).val x = t.val fun i => x (other a b i)
  | .num _ | .var _ => rfl
  | .add p q => by show (p.swap a b).val x + (q.swap a b).val x = _; rw [swap_val a b x p, swap_val a b x q]; rfl
  | .sub p q => by show (p.swap a b).val x - (q.swap a b).val x = _; rw [swap_val a b x p, swap_val a b x q]; rfl
  | .mul p q => by show (p.swap a b).val x * (q.swap a b).val x = _; rw [swap_val a b x p, swap_val a b x q]; rfl
  | .over p n => by show (p.swap a b).val x / OfNat.ofNat (n + 1) = _; rw [swap_val a b x p]; rfl
  | .pow p k => by show (p.swap a b).val x ^ k = _; rw [swap_val a b x p]; rfl

variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

/-- Whether the values of these unknowns ascend. -/
def Ascend (x : Nat → K) : List Nat → Prop
  | a :: b :: l => 0 ≤ x b - x a ∧ Ascend x (b :: l)
  | _ => True

/-- Whether neighbours in this list can change places without a change of what holds. -/
def Trade (q : (Nat → K) → Prop) : List Nat → Prop
  | a :: b :: l => (∀ x, q x → q fun i => x (other a b i)) ∧ a ∉ b :: l ∧ Trade q (b :: l)
  | _ => True

/-- The first unknown goes to its place among others that ascend. -/
theorem insert {q : (Nat → K) → Prop} : (l : List Nat) → (a : Nat) → Trade q (a :: l) → (x : Nat → K) → q x → Ascend x l →
    ∃ y, q y ∧ Ascend y (a :: l) ∧ (∀ i, i ∉ a :: l → y i = x i) ∧ ∀ m, (∀ i, i ∈ a :: l → m ≤ x i) → ∀ i, i ∈ a :: l → m ≤ y i
  | [], a, _, x, h, _ => ⟨x, h, trivial, fun _ _ => rfl, fun _ h => h⟩
  | b :: l, a, t, x, h, s => by
      by_cases e : x a ≤ x b
      · exact ⟨x, h, ⟨by grind, s⟩, fun _ _ => rfl, fun _ h => h⟩
      have hab : a ≠ b := fun e => t.2.1 (e ▸ List.mem_cons_self ..)
      have va : x (other a b a) = x b := by simp [other]
      have vb : x (other a b b) = x a := by simp [other, Ne.symm hab]
      have rest (i : Nat) (h1 : i ≠ a) (h2 : i ≠ b) : x (other a b i) = x i := by simp [other, h1, h2]
      have same (r : List Nat) (h1 : a ∉ r) (h2 : b ∉ r) : ∀ i, i ∈ r → x (other a b i) = x i := fun i hi =>
        rest i (fun e => h1 (e ▸ hi)) (fun e => h2 (e ▸ hi))
      have keep : (r : List Nat) → a ∉ r → b ∉ r → Ascend x r → Ascend (fun i => x (other a b i)) r := fun r => by
        induction r with
        | nil => exact fun _ _ _ => trivial
        | cons c r ih =>
          cases r with
          | nil => exact fun _ _ _ => trivial
          | cons d r =>
            intro h1 h2 h3
            have hc := same _ h1 h2 c (List.mem_cons_self ..)
            have hd := same _ h1 h2 d (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            refine ⟨?_, ih (fun h => h1 (List.mem_cons_of_mem _ h)) (fun h => h2 (List.mem_cons_of_mem _ h)) h3.2⟩
            show 0 ≤ x (other a b d) - x (other a b c)
            rw [hc, hd]; exact h3.1
      have hb : b ∉ l := by
        cases l with
        | nil => exact List.not_mem_nil
        | cons c l => exact t.2.2.2.1
      have ha : a ∉ l := fun h => t.2.1 (List.mem_cons_of_mem _ h)
      have low : ∀ i, i ∈ l → x b ≤ x i := by
        have : (r : List Nat) → (c : Nat) → Ascend x (c :: r) → ∀ i, i ∈ r → x c ≤ x i := fun r => by
          induction r with
          | nil => exact fun _ _ _ h => absurd h (List.not_mem_nil)
          | cons d r ih =>
            intro c h i hi
            have h1 : 0 ≤ x d - x c := h.1
            rcases List.mem_cons.mp hi with e | e
            · rw [e]; grind
            · have := ih d h.2 i e; grind
        exact this l b s
      have s' : Ascend x l := by
        cases l with
        | nil => trivial
        | cons c l => exact s.2
      obtain ⟨y, h1, h2, h3, h4⟩ := insert l b t.2.2 (fun i => x (other a b i)) (t.1 x h) (keep l ha hb s')
      have ya : y a = x b := by rw [h3 a t.2.1]; exact va
      refine ⟨y, h1, ⟨?_, h2⟩, fun i hi => ?_, fun m hm i hi => ?_⟩
      · have := h4 (x b) (fun i hi => by
          rcases List.mem_cons.mp hi with e' | e'
          · rw [e', vb]; grind
          · rw [same l ha hb i e']; exact low i e') b (List.mem_cons_self ..)
        rw [ya]; grind
      · rw [h3 i fun h => hi (List.mem_cons_of_mem _ h)]
        exact rest i (fun e => hi (e ▸ List.mem_cons_self ..)) (fun e => hi (e ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      · rcases List.mem_cons.mp hi with e' | e'
        · rw [e', ya]; exact hm b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        · refine h4 m (fun i hi => ?_) i e'
          rcases List.mem_cons.mp hi with e'' | e''
          · rw [e'', vb]; exact hm a (List.mem_cons_self ..)
          · rw [same l ha hb i e'']; exact hm i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e''))

theorem ascending {q : (Nat → K) → Prop} : (l : List Nat) → Trade q l → (x : Nat → K) → q x → ∃ y, q y ∧ Ascend y l
  | [], _, x, h => ⟨x, h, trivial⟩
  | a :: l, t, x, h => by
      have t' : Trade q l := by
        cases l with
        | nil => trivial
        | cons b l => exact t.2.2
      obtain ⟨y, h1, h2⟩ := ascending l t' x h
      obtain ⟨z, h3, h4, _⟩ := insert l a t y h1 h2
      exact ⟨z, h3, h4⟩

variable [IsCharP K 0]

theorem swap_by (a b : Nat) : (t : Tree) → (t.swap a b).by = t.by
  | .num _ | .var _ => rfl
  | .add p q | .sub p q => by show (p.swap a b).by.lcm (q.swap a b).by = _; rw [swap_by a b p, swap_by a b q]; rfl
  | .mul p q => by show (p.swap a b).by * (q.swap a b).by = _; rw [swap_by a b p, swap_by a b q]; rfl
  | .over p n => by show (p.swap a b).by * (n + 1) = _; rw [swap_by a b p]; rfl
  | .pow p k => by show (p.swap a b).by ^ k = _; rw [swap_by a b p]; rfl

theorem clears (t : Tree) : (0 : K) < (t.by : K) := OrderedRing.pos_natCast_of_pos (R := K) t.by t.by_pos

theorem All.at {α : Type} {p : α → Prop} {z : α} : (l : List α) → All p l → (i : Nat) → i < l.length → p (l.getD i z)
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | x :: l, t, 0, _ => by simpa using t.1
  | x :: l, t, i + 1, h => by simpa using All.at l t.2 i (Nat.lt_of_succ_lt_succ h)

/-- Rows that become each other hold for both points. -/
theorem moved_all {B a b : Nat} {sign : Bool} {rows : List Tree} {r : K → Prop}
    (up : ∀ c d u v : K, 0 < c → 0 < d → c * u = d * v → r v → r u) (minus : sign = true → ∀ u : K, r (0 - u) → r u)
    (x : Nat → K) (h : All (fun t => r (t.val x)) rows) : (l : List Tree) → (m : List Nat) → moved B a b sign rows l m = true →
    All (fun t => r (t.val fun i => x (other a b i))) l
  | [], _, _ => trivial
  | t :: l, k :: m, e => by
      simp only [moved, Bool.and_eq_true, Bool.or_eq_true] at e
      refine ⟨?_, moved_all up minus x h l m e.2⟩
      have h1 := All.at (p := fun t => r (t.val x)) (z := .num 0) rows h k (Nat.blt_eq.mp e.1.1)
      show r (t.val fun i => x (other a b i))
      rw [← swap_val]
      rcases e.1.2 with g | g
      · have h2 := equal_eq x g
        rw [Tree.clear x, Tree.clear x] at h2
        exact up _ _ _ _ (clears _) (clears _) h2 h1
      · have h2 := equal_eq x g.2
        rw [Tree.clear x, Tree.clear x] at h2
        have h3 := up _ _ _ _ (clears _) (clears _) h2 h1
        have h4 : (Tree.sub (.num 0) (t.swap a b)).val x = 0 - (t.swap a b).val x := by
          show run x (.num 0) - _ = _; rw [run_zero]
        exact minus g.1 _ (h4 ▸ h3)

/-- A point where these unknowns ascend. Every row holds, and p has the same value. -/
theorem sorted (x : Nat → K) (B : Nat) (l : List Nat) (least strict zero : List Tree) (p : Tree) (m : List (List Nat × List Nat × List Nat))
    (h : trades B least strict zero p l m = true) (h1 : All (fun t => 0 ≤ t.val x) least) (h2 : All (fun t => 0 < t.val x) strict)
    (h3 : All (fun t => t.val x = 0) zero) :
    ∃ y : Nat → K, All (fun t => 0 ≤ t.val y) least ∧ All (fun t => 0 < t.val y) strict ∧ All (fun t => t.val y = 0) zero ∧
      Ascend y l ∧ p.val y = p.val x := by
  have trade : (l : List Nat) → (m : List (List Nat × List Nat × List Nat)) → trades B least strict zero p l m = true →
      Trade (fun y : Nat → K => All (fun t => 0 ≤ t.val y) least ∧ All (fun t => 0 < t.val y) strict ∧ All (fun t => t.val y = 0) zero ∧
        p.val y = p.val x) l := fun l => by
    induction l with
    | nil => exact fun _ _ => trivial
    | cons a l ih =>
      intro m e
      cases l with
      | nil => trivial
      | cons b l =>
        cases m with
        | nil => simp [trades] at e
        | cons i m =>
          simp only [trades, Bool.and_eq_true, Bool.not_eq_true'] at e
          obtain ⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩ := e
          have sign {c d u v : K} (hc : 0 < c) (hd : 0 < d) (g : c * u = d * v) (h : 0 < v) : 0 < u := by
            by_cases hu : 0 < u
            · exact hu
            · have := OrderedRing.mul_pos hd h
              have := OrderedRing.mul_nonneg (Std.le_of_lt hc) (b := - u) (by grind)
              grind
          have none {c d u v : K} (hc : 0 < c) (g : c * u = d * v) (h : v = 0) : u = 0 := by
            have h1 : c * u = 0 := by rw [g, h, Semiring.mul_zero]
            rcases Field.of_mul_eq_zero h1 with e | e
            · grind
            · exact e
          refine ⟨fun y q => ⟨moved_all (r := fun v => 0 ≤ v) (fun c d u v hc hd g h => ?_) (fun h => absurd h (by decide)) y q.1 _ _ e1,
            moved_all (r := fun v => 0 < v) (fun c d u v hc hd g h => sign hc hd g h) (fun h => absurd h (by decide)) y q.2.1 _ _ e2,
            moved_all (r := fun v => v = 0) (fun c d u v hc _ g h => none hc g h) (fun _ u h => by grind) y q.2.2.1 _ _ e3, ?_⟩, ?_, ih m e6⟩
          · by_cases hv : 0 < v
            · exact Std.le_of_lt (sign hc hd g hv)
            · have : u = 0 := none hc g (by grind)
              grind
          · rw [← q.2.2.2, ← swap_val]
            have h1 := equal_eq y e4
            rw [Tree.clear y, Tree.clear y, swap_by] at h1
            have h2 := clears (K := K) p
            have h3 : (p.by : K) * ((p.swap a b).val y - p.val y) = 0 := by grind
            rcases Field.of_mul_eq_zero h3 with e | e <;> grind
          · intro g; rw [List.contains_iff_mem.mpr g] at e5; exact absurd e5 (by decide)
  obtain ⟨y, h4, h5⟩ := ascending l (trade l m h) x ⟨h1, h2, h3, rfl⟩
  exact ⟨y, h4.1, h4.2.1, h4.2.2.1, h5, h4.2.2.2⟩
end
end Nietslov.Squares
