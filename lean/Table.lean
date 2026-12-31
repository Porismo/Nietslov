import Lean.Elab.Tactic.ElabTerm

/-- Prove that two terms are equal if both compute to the same. The kernel alone
computes them, which is much faster than a check before that. -/
elab "kernel_rfl" : tactic => Lean.Elab.Tactic.closeMainGoalUsing `kernel_rfl fun goal _ => do
  let some (_, a, _) := (← Lean.instantiateMVars goal).eq? | throwError "the goal is no equation"
  Lean.Meta.mkEqRefl a

/-! Choices that leave the same running numbers admit the same continuations,
so a table may combine them. `table` proves this for every finite question,
every order of the choices and every summary below. An exported file states
its question in full, writes the table as one small function per choice, and
lets the kernel check that these functions are the table of that question. -/
namespace Nietslov.Table

/-! The kernel calculates with natural numbers at once but unfolds what is defined
on integers, so these are the operations of `Bin` in as few steps as possible. -/

/-- `m - n` for natural numbers. -/
noncomputable def gap (m n : Nat) : Int :=
  @Nat.rec (fun _ => Int) (Int.ofNat (Nat.sub m n)) (fun k _ => Int.negSucc k) (Nat.sub n m)
/-- `-n` for a natural number. -/
noncomputable def minus (n : Nat) : Int := @Nat.rec (fun _ => Int) (Int.ofNat 0) (fun k _ => Int.negSucc k) n

noncomputable def plus (a b : Int) : Int :=
  @Int.rec (fun _ => Int)
    (fun m => @Int.rec (fun _ => Int) (fun n => Int.ofNat (Nat.add m n)) (fun n => gap m (Nat.succ n)) b)
    (fun m => @Int.rec (fun _ => Int) (fun n => gap n (Nat.succ m))
      (fun n => Int.negSucc (Nat.succ (Nat.add m n))) b) a
noncomputable def times (a b : Int) : Int :=
  @Int.rec (fun _ => Int)
    (fun m => @Int.rec (fun _ => Int) (fun n => Int.ofNat (Nat.mul m n)) (fun n => minus (Nat.mul m (Nat.succ n))) b)
    (fun m => @Int.rec (fun _ => Int) (fun n => minus (Nat.mul (Nat.succ m) n))
      (fun n => Int.ofNat (Nat.mul (Nat.succ m) (Nat.succ n))) b) a

/-- `a ≤ b` -/
noncomputable def leb (a b : Int) : Bool :=
  @Int.rec (fun _ => Bool)
    (fun m => @Int.rec (fun _ => Bool) (fun n => Nat.ble m n) (fun _ => false) b)
    (fun m => @Int.rec (fun _ => Bool) (fun _ => true) (fun n => Nat.ble n m) b) a
noncomputable def opposite (a : Int) : Int :=
  @Int.rec (fun _ => Int) minus (fun n => Int.ofNat (Nat.succ n)) a
noncomputable def larger (a b : Int) : Int := @Bool.rec (fun _ => Int) a b (leb a b)
noncomputable def smaller (a b : Int) : Int := @Bool.rec (fun _ => Int) b a (leb a b)
noncomputable def raised (a : Int) (k : Nat) : Int :=
  @Int.rec (fun _ => Int) (fun m => Int.ofNat (Nat.pow m k)) (fun m =>
    @Nat.rec (fun _ => Int) (Int.ofNat (Nat.pow (Nat.succ m) k)) (fun _ _ => minus (Nat.pow (Nat.succ m) k))
      (Nat.mod k 2)) a

theorem gap_eq (m n : Nat) : gap m n = (m : Int) - n := by
  unfold gap
  cases h : Nat.sub n m with
  | zero => have : n - m = 0 := h; show ((m - n : Nat) : Int) = _; omega
  | succ k => have : n - m = k + 1 := h; show Int.negSucc k = _; omega
theorem minus_eq (n : Nat) : minus n = -(n : Int) := by cases n <;> rfl
theorem plus_eq (a b : Int) : plus a b = a + b := by
  cases a <;> cases b <;> simp only [plus, gap_eq] <;> first | rfl | (simp only [Int.ofNat_eq_natCast]; omega)
theorem times_eq (a b : Int) : times a b = a * b := by
  cases a <;> cases b <;> simp only [times, minus_eq] <;> rfl

theorem leb_eq (a b : Int) : leb a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  cases a <;> cases b <;> simp [leb, Nat.ble_eq] <;> omega

theorem opposite_eq (a : Int) : opposite a = -a := by
  cases a with
  | ofNat n => exact minus_eq n
  | negSucc n => rfl
theorem larger_eq (a b : Int) : larger a b = Max.max a b := by
  unfold larger; rw [leb_eq]; by_cases h : a ≤ b <;> simp [h] <;> omega
theorem smaller_eq (a b : Int) : smaller a b = Min.min a b := by
  unfold smaller; rw [leb_eq]; by_cases h : a ≤ b <;> simp [h] <;> omega
theorem raised_eq (a : Int) (k : Nat) : raised a k = a ^ k := by
  cases a with
  | ofNat m => simp [raised, Int.natCast_pow]
  | negSucc m =>
    have : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
    rw [this]
    have two : ∀ (z : Int) n, (-z) ^ (2 * n) = z ^ (2 * n) := fun z n => by
      rw [Int.pow_mul, Int.pow_mul, show (-z) ^ 2 = z ^ 2 by simp [Int.pow_succ, Int.neg_mul_neg]]
    have e := Nat.div_add_mod k 2
    show @Nat.rec (fun _ => Int) _ _ (k % 2) = _
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] at e ⊢
    · rw [← e, Nat.add_zero, two]; exact Int.natCast_pow ..
    · rw [← e, Int.pow_succ, two]
      show minus (Nat.pow (Nat.succ m) _) = _
      rw [minus_eq, Int.mul_neg, ← Int.pow_succ]; exact congrArg _ (Int.natCast_pow ..)

inductive Bin where | add | sub | mul | max | min | mod

def Bin.eval : Bin → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .max, a, b => Max.max a b
  | .min, a, b => Min.min a b
  | .mod, a, b => a % b

noncomputable def Bin.run : Bin → Int → Int → Int
  | .add, a, b => plus a b
  | .sub, a, b => plus a (opposite b)
  | .mul, a, b => times a b
  | .max, a, b => larger a b
  | .min, a, b => smaller a b
  | .mod, a, b => Int.emod a b

theorem Bin.run_eq (op : Bin) (a b : Int) : op.run a b = op.eval a b := by
  cases op <;> simp only [run, eval, plus_eq, opposite_eq, times_eq, larger_eq, smaller_eq] <;> first | rfl | omega

/-- `p + c * z`, without the factor if it is one. -/
noncomputable def gained (p c z : Int) : Int :=
  @Bool.rec (fun _ => Int) (plus p (times c z)) (plus p z) (leb c 1 && leb 1 c)
theorem gained_eq (p c z : Int) : gained p c z = p + c * z := by
  unfold gained; rw [leb_eq, leb_eq]
  by_cases h : c = 1
  · subst h; simp [plus_eq]
  · have : (decide (c ≤ 1) && decide (1 ≤ c)) = false := by simp; omega
    rw [this]; simp [plus_eq, times_eq]

/-- An integer expression. Earlier choices turn parts of it into `val`. -/
inductive Term where
  | num (z : Int)
  | val (z : Int)
  | var (j : Nat)
  | bin (op : Bin) (a b : Term)
  | pow (a : Term) (k : Nat)
  | look (l : List Int) (a : Term)

/-- The entry at a place of a list, counted from zero. -/
def nth : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => nth l n
def pick (l : List Int) (z : Int) : Int := nth l z.toNat

abbrev Point := Nat → Int
def zero : Point := fun _ => 0
def set (x : Point) (j : Nat) (v : Int) : Point := fun i => cond (Nat.beq i j) v (x i)

def Term.eval (x : Point) : Term → Int
  | .num z => z
  | .val z => z
  | .var j => x j
  | .bin op a b => op.eval (a.eval x) (b.eval x)
  | .pow a k => a.eval x ^ k
  | .look l a => pick l (a.eval x)

def Term.known : Term → Option Int
  | .num z => some z
  | .val z => some z
  | _ => none

noncomputable def Term.join (op : Bin) (a b : Term) : Term :=
  match a.known, b.known with
  | some u, some v => .val (op.run u v)
  | _, _ => .bin op a b

noncomputable def Term.power (a : Term) (k : Nat) : Term :=
  match a.known with
  | some u => .val (raised u k)
  | none => .pow a k

def Term.peek (l : List Int) (a : Term) : Term :=
  match a.known with
  | some u => .val (pick l u)
  | none => .look l a

/-- Choose `v` for variable `j` and evaluate whatever that completes. -/
noncomputable def Term.choose (j : Nat) (v : Int) : Term → Term
  | .num z => .num z
  | .val z => .val z
  | .var i => cond (Nat.beq i j) (.val v) (.var i)
  | .bin op a b => .join op (a.choose j v) (b.choose j v)
  | .pow a k => .power (a.choose j v) k
  | .look l a => .peek l (a.choose j v)

def Term.has (j : Nat) : Term → Bool
  | .var i => Nat.beq i j
  | .bin _ a b => a.has j || b.has j
  | .pow a _ => a.has j
  | .look _ a => a.has j
  | _ => false

/-- A variable of the term, if it has one. -/
def Term.first : Term → Option Nat
  | .var j => some j
  | .bin _ a b => a.first.or b.first
  | .pow a _ => a.first
  | .look _ a => a.first
  | _ => none

/-- Does the term consist of `j` and numbers of the question? -/
def Term.alone (j : Nat) : Term → Bool
  | .num _ => true
  | .val _ => false
  | .var i => Nat.beq i j
  | .bin _ a b => a.alone j && b.alone j
  | .pow a _ => a.alone j
  | .look _ a => a.alone j

theorem Term.eval_alone {t : Term} {j : Nat} (h : t.alone j = true) (x : Point) :
    t.eval (set zero j (x j)) = t.eval x := by
  induction t with
  | num => rfl
  | val => cases h
  | var i => simp only [alone] at h; simp [eval, set, Nat.eq_of_beq_eq_true h]
  | bin op a b ha hb => simp only [alone, Bool.and_eq_true] at h; simp [eval, ha h.1, hb h.2]
  | pow a k ha => simp only [alone] at h; simp [eval, ha h]
  | look l a ha => simp only [alone] at h; simp [eval, ha h]

theorem Term.eval_known {t : Term} {z : Int} (x : Point) (h : t.known = some z) : t.eval x = z := by
  cases t with
  | num n => simp only [known, Option.some.injEq] at h; subst h; rfl
  | val v => simp only [known, Option.some.injEq] at h; subst h; rfl
  | var _ | bin _ _ _ | pow _ _ | look _ _ => simp only [known] at h; cases h

theorem Term.eval_join (x : Point) (op : Bin) (a b : Term) :
    (join op a b).eval x = op.eval (a.eval x) (b.eval x) := by
  unfold join
  split
  · rename_i u v hu hv; simp [eval, eval_known x hu, eval_known x hv, Bin.run_eq]
  · rfl

theorem Term.eval_power (x : Point) (a : Term) (k : Nat) : (power a k).eval x = a.eval x ^ k := by
  unfold power
  split
  · rename_i u hu; simp [eval, eval_known x hu, raised_eq]
  · rfl

theorem Term.eval_peek (x : Point) (l : List Int) (a : Term) :
    (peek l a).eval x = pick l (a.eval x) := by
  unfold peek
  split
  · rename_i u hu; simp [eval, eval_known x hu]
  · rfl

theorem Term.eval_choose (x : Point) (j : Nat) (v : Int) (t : Term) :
    (t.choose j v).eval x = t.eval (set x j v) := by
  induction t with
  | num | val => rfl
  | var i => simp only [choose, eval, set]; cases Nat.beq i j <;> rfl
  | bin op a b ha hb => simp only [choose, eval_join, eval, ha, hb]
  | pow a k ha => simp only [choose, eval_power, eval, ha]
  | look l a ha => simp only [choose, eval_peek, eval, ha]

theorem Term.eval_set {t : Term} {j : Nat} (h : t.has j = false) (x : Point) (v : Int) :
    t.eval (set x j v) = t.eval x := by
  induction t with
  | num | val => rfl
  | var i => simp only [has] at h; simp [eval, set, h]
  | bin op a b ha hb => simp only [has, Bool.or_eq_false_iff] at h; simp [eval, ha h.1, hb h.2]
  | pow a k ha => simp only [has] at h; simp [eval, ha h]
  | look l a ha => simp only [has] at h; simp [eval, ha h]

/-- Evaluate a number before it becomes part of a table entry. -/
noncomputable def force {α : Type} (z : Int) (f : Int → α) : α :=
  @Int.rec (fun _ => α)
    (fun n => @Nat.rec (fun _ => α) (f (Int.ofNat 0)) (fun k _ => f (Int.ofNat (Nat.succ k))) n)
    (fun n => @Nat.rec (fun _ => α) (f (Int.negSucc 0)) (fun k _ => f (Int.negSucc (Nat.succ k))) n) z

theorem force_eq {α : Type} (z : Int) (f : Int → α) : force z f = f z := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

noncomputable abbrev Term.hold {α : Type} : Term → (Term → α) → α
  | .val z, k => force z fun z => k (.val z)
  | .bin op a b, k => a.hold fun a => b.hold fun b => k (.bin op a b)
  | .pow a n, k => a.hold fun a => k (.pow a n)
  | .look l a, k => a.hold fun a => k (.look l a)
  | t, k => k t

theorem Term.hold_eq {α : Type} (t : Term) : ∀ k : Term → α, t.hold k = k t := by
  induction t with
  | num | var => intro k; rfl
  | val z => intro k; simp [hold, force_eq]
  | bin op a b ha hb => intro k; simp [hold, ha, hb]
  | pow a n ha => intro k; simp [hold, ha]
  | look l a ha => intro k; simp [hold, ha]

abbrev Sum := List (Int × Term)

def value (x : Point) : Sum → Int
  | [] => 0
  | (c, t) :: ts => c * t.eval x + value x ts

def touches (j : Nat) : Sum → Bool
  | [] => false
  | (_, t) :: ts => t.has j || touches j ts

theorem value_set {j : Nat} {ts : Sum} (h : touches j ts = false) (x : Point) (v : Int) :
    value (set x j v) ts = value x ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [touches, Bool.or_eq_false_iff] at h
    simp [value, Term.eval_set h.1, ih h.2]

/-- Move every completed term into the running sum. Stop after the last change. -/
noncomputable abbrev take {α : Type} (j : Nat) (v : Int) : Int → Sum → (Int → Sum → α) → α
  | p, [], k => k p []
  | p, (c, t) :: ts, k =>
    match t.has j with
    | false => take j v p ts fun p ts => k p ((c, t) :: ts)
    | true =>
      match (t.choose j v).known, touches j ts with
      | some z, false => k (gained p c z) ts
      | some z, true => take j v (gained p c z) ts k
      | none, false => (t.choose j v).hold fun t => k p ((c, t) :: ts)
      | none, true => (t.choose j v).hold fun t => take j v p ts fun p ts => k p ((c, t) :: ts)

theorem take_spec {α : Type} (j : Nat) (v : Int) (ts : Sum) : ∀ p, ∃ q us,
    (∀ k : Int → Sum → α, take j v p ts k = k q us) ∧
      ∀ x, q + value x us = p + value (set x j v) ts := by
  induction ts with
  | nil => intro p; exact ⟨p, [], fun _ => rfl, fun _ => rfl⟩
  | cons t ts ih =>
    obtain ⟨c, t⟩ := t
    intro p
    cases ht : t.has j with
    | false =>
      obtain ⟨q, us, hk, hv⟩ := ih p
      refine ⟨q, (c, t) :: us, fun k => by simp [take, ht, hk], fun x => ?_⟩
      have := hv x
      simp only [value, Term.eval_set ht]; omega
    | true =>
      cases hz : (t.choose j v).known with
      | some z =>
        have e : ∀ x, t.eval (set x j v) = z := fun x =>
          (Term.eval_choose x j v t).symm.trans (Term.eval_known x hz)
        cases hs : touches j ts with
        | false => exact ⟨p + c * z, ts, fun k => by simp [take, ht, hz, hs, gained_eq], fun x => by
            simp only [value, e, value_set hs]; omega⟩
        | true =>
          obtain ⟨q, us, hk, hv⟩ := ih (p + c * z)
          exact ⟨q, us, fun k => by simp [take, ht, hz, hs, gained_eq, hk], fun x => by
            rw [hv x, value, e]; omega⟩
      | none =>
        cases hs : touches j ts with
        | false => exact ⟨p, (c, t.choose j v) :: ts, fun k => by
            simp [take, ht, hz, hs, Term.hold_eq], fun x => by
              simp only [value, Term.eval_choose, value_set hs]⟩
        | true =>
          obtain ⟨q, us, hk, hv⟩ := ih p
          refine ⟨q, (c, t.choose j v) :: us, fun k => by
            simp [take, ht, hz, hs, hk, Term.hold_eq], fun x => ?_⟩
          have := hv x
          simp only [value, Term.eval_choose]; omega

inductive Rel where | eq | ne | le

def Rel.holds : Rel → Int → Bool
  | .eq, z => decide (z = 0)
  | .ne, z => !decide (z = 0)
  | .le, z => decide (z ≤ 0)

/-- A comparison of `sum + rest` with zero. -/
structure Row where
  rel : Rel
  sum : Int
  rest : Sum

def Row.holds (x : Point) (r : Row) : Bool := r.rel.holds (r.sum + value x r.rest)

/-- The choices that remain, each with its values. Repeated values count separately. -/
abbrev Box := List (Nat × List Int)

/-- The values of `j`, and the choices listed after it. -/
def seek (j : Nat) : Box → Option (List Int × Box)
  | [] => none
  | (i, d) :: box => cond (Nat.beq j i) (some (d, box)) (seek j box)

theorem seek_spec {j : Nat} {d : List Int} {after : Box} : ∀ {box : Box},
    seek j box = some (d, after) → (j, d) ∈ box ∧ after ⊆ box := by
  intro box
  induction box with
  | nil => intro h; cases h
  | cons c box ih =>
    obtain ⟨i, e⟩ := c
    intro h
    simp only [seek] at h
    cases hj : Nat.beq j i with
    | true =>
      simp only [hj, Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [Nat.eq_of_beq_eq_true hj], List.subset_cons_self _ _⟩
    | false =>
      simp only [hj, Bool.cond_false] at h
      exact ⟨.tail _ (ih h).1, fun _ m => .tail _ ((ih h).2 m)⟩

def Fits (box : Box) (x : Point) : Prop := ∀ c ∈ box, x c.1 ∈ c.2

def low : List Int → Int
  | [] => 0
  | [a] => a
  | a :: l => min a (low l)

def high : List Int → Int
  | [] => 0
  | [a] => a
  | a :: l => max a (high l)

theorem low_le {l : List Int} {a : Int} (h : a ∈ l) : low l ≤ a := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    cases l with
    | nil =>
      simp only [List.mem_singleton] at h
      subst h
      exact Int.le_refl _
    | cons c l => rcases List.mem_cons.mp h with rfl | h
                  · simp only [low]; omega
                  · have := ih h; simp only [low] at this ⊢; omega

theorem le_high {l : List Int} {a : Int} (h : a ∈ l) : a ≤ high l := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    cases l with
    | nil =>
      simp only [List.mem_singleton] at h
      subst h
      exact Int.le_refl _
    | cons c l => rcases List.mem_cons.mp h with rfl | h
                  · simp only [high]; omega
                  · have := ih h; simp only [high] at this ⊢; omega

/-- Bounds on what the remaining choices can still add, if each term waits for
one of them. The search for a variable starts where the last one ended, so that
a long sum is read once. -/
def reach (box : Box) : Box → Sum → Option (Int × Int)
  | _, [] => some (0, 0)
  | near, (c, t) :: ts =>
    match t.first with
    | none => none
    | some j =>
      match t.alone j, (seek j near).or (seek j box) with
      | true, some (d, near) =>
        match reach box near ts with
        | none => none
        | some (a, b) =>
          let e := d.map fun v => c * t.eval (set zero j v)
          some (low e + a, high e + b)
      | _, _ => none

theorem reach_spec {box : Box} {x : Point} (fit : Fits box x) : ∀ {ts : Sum} {near : Box} {a b : Int},
    near ⊆ box → reach box near ts = some (a, b) → a ≤ value x ts ∧ value x ts ≤ b := by
  intro ts
  induction ts with
  | nil => intro _ a b _ h; simp only [reach, Option.some.injEq, Prod.mk.injEq] at h; simp [value]; omega
  | cons t ts ih =>
    intro near a b sub h
    obtain ⟨c, t⟩ := t
    simp only [reach] at h
    split at h
    · cases h
    rename_i j _
    split at h
    · rename_i d after alone found
      have ⟨mem, sub⟩ : (j, d) ∈ box ∧ after ⊆ box := by
        rcases Option.or_eq_some_iff.mp found with found | ⟨_, found⟩
        · exact ⟨sub (seek_spec found).1, fun _ m => sub ((seek_spec found).2 m)⟩
        · exact seek_spec found
      split at h
      · cases h
      · rename_i a' b' hr
        have m : c * t.eval (set zero j (x j)) ∈ d.map fun v => c * t.eval (set zero j v) :=
          List.mem_map_of_mem (f := fun v => c * t.eval (set zero j v)) (fit _ mem)
        rw [Term.eval_alone alone] at m
        have := ih sub hr; have := low_le m; have := le_high m
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        simp only [value]; omega
    · cases h

/-- `cond` in one step. -/
noncomputable def pass {α : Type} (stop : α) (b : Bool) (go : α) : α := @Bool.rec (fun _ => α) stop go b
theorem pass_eq {α : Type} (stop : α) (b : Bool) (go : α) : pass stop b go = cond b go stop := by cases b <;> rfl

noncomputable def ifZero {α : Type} (stop : α) (p : Int) (go : α) : α :=
  @Int.rec (fun _ => α) (fun n => @Nat.rec (fun _ => α) go (fun _ _ => stop) n) (fun _ => stop) p
noncomputable def ifNonzero {α : Type} (stop : α) (p : Int) (go : α) : α :=
  @Int.rec (fun _ => α) (fun n => @Nat.rec (fun _ => α) stop (fun _ _ => go) n) (fun _ => go) p
noncomputable def ifNonpos {α : Type} (stop : α) (p : Int) (go : α) : α :=
  @Int.rec (fun _ => α) (fun n => @Nat.rec (fun _ => α) go (fun _ _ => stop) n) (fun _ => go) p

/-- Continue with a completed comparison only if it holds. -/
noncomputable abbrev finish {α : Type} (stop : α) (rel : Rel) (p : Int) (go : α) : α :=
  match rel with
  | .eq => ifZero stop p go
  | .ne => ifNonzero stop p go
  | .le => ifNonpos stop p go

theorem finish_eq {α : Type} (stop : α) (rel : Rel) (p : Int) (go : α) :
    finish stop rel p go = cond (rel.holds p) go stop := by
  rcases p with (_ | n) | n <;> cases rel <;> rfl

/-- Keep `p` between two bounds, or stop. -/
noncomputable def within {α : Type} (stop : α) (p a b : Int) (go : Int → α) : α :=
  force p fun p => pass stop (leb a p) (pass stop (leb p b) (go p))

/-- Keep `p` at most `b`, or stop. Below `a` the comparison is certain, so use `a`. -/
noncomputable def atMost {α : Type} (stop : α) (p a b : Int) (go : Int → α) : α :=
  force p fun p => pass stop (leb p b) (pass (go p) (leb p a) (go a))

/-- Forget what no longer matters and stop when no continuation can succeed. -/
noncomputable abbrev carry {α : Type} (stop : α) (rel : Rel) (p : Int) (r : Option (Int × Int))
    (go : Int → α) : α :=
  match rel, r with
  | .eq, some (a, b) => within stop p (-b) (-a) go
  | .le, some (a, b) => atMost stop p (-b) (-a) go
  | _, _ => force p go

theorem carry_spec {α : Type} (stop : α) (rel : Rel) (p : Int) (r : Option (Int × Int)) :
    ((∀ go : Int → α, carry stop rel p r go = stop) ∧
      ∀ z, (∀ a b, r = some (a, b) → a ≤ z ∧ z ≤ b) → rel.holds (p + z) = false) ∨
    ∃ q, (∀ go : Int → α, carry stop rel p r go = go q) ∧
      ∀ z, (∀ a b, r = some (a, b) → a ≤ z ∧ z ≤ b) → rel.holds (p + z) = rel.holds (q + z) := by
  unfold carry
  split
  · rename_i a b
    simp only [within, leb_eq, force_eq, pass_eq]
    by_cases h : -b ≤ p <;> by_cases h' : p ≤ -a
    · exact .inr ⟨p, fun go => by simp [h, h'], fun _ _ => rfl⟩
    all_goals
      refine .inl ⟨fun go => by simp [h, h'], fun z hz => ?_⟩
      have := hz a b rfl
      simp only [Rel.holds, decide_eq_false_iff_not]; omega
  · rename_i a b
    simp only [atMost, leb_eq, force_eq, pass_eq]
    by_cases h : p ≤ -a
    · by_cases h' : p ≤ -b
      · refine .inr ⟨-b, fun go => by simp [h, h'], fun z hz => ?_⟩
        have := hz a b rfl
        simp only [Rel.holds]; congr 1; apply propext; omega
      · exact .inr ⟨p, fun go => by simp [h, h'], fun _ _ => rfl⟩
    · refine .inl ⟨fun go => by simp [h], fun z hz => ?_⟩
      have := hz a b rfl
      simp only [Rel.holds, decide_eq_false_iff_not]; omega
  · exact .inr ⟨p, fun go => force_eq p go, fun _ _ => rfl⟩

def anyTouches (j : Nat) : List Row → Bool
  | [] => false
  | r :: rs => touches j r.rest || anyTouches j rs

theorem all_set {j : Nat} {rs : List Row} (h : anyTouches j rs = false) (x : Point) (v : Int) :
    rs.all (Row.holds (set x j v)) = rs.all (Row.holds x) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [anyTouches, Bool.or_eq_false_iff] at h
    simp [Row.holds, value_set h.1, ih h.2]

theorem anyTouches_append (j : Nat) (rs qs : List Row) :
    anyTouches j (rs ++ qs) = (anyTouches j rs || anyTouches j qs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.cons_append, anyTouches, ih, Bool.or_assoc]

/-- One digit for each choice that a term depends on. -/
def Term.uses : Term → Nat
  | .var i => Nat.pow 2 i
  | .bin _ a b => Nat.lor a.uses b.uses
  | .pow a _ | .look _ a => a.uses
  | .num _ | .val _ => 0

theorem Term.uses_eq (j : Nat) (t : Term) : t.uses.testBit j = t.has j := by
  induction t with
  | num | val => exact Nat.zero_testBit j
  | var i =>
    show (2 ^ i).testBit j = Nat.beq i j
    rw [Nat.testBit_two_pow, Bool.eq_iff_iff, decide_eq_true_iff]
    exact (iff_of_eq Nat.beq_eq).symm
  | bin op a b ha hb => rw [has, ← ha, ← hb]; exact Nat.testBit_or ..
  | pow a k ha => exact ha
  | look l a ha => exact ha

def uses : Sum → Nat
  | [] => 0
  | (_, t) :: ts => Nat.lor t.uses (uses ts)

theorem uses_eq (j : Nat) (ts : Sum) : (uses ts).testBit j = touches j ts := by
  induction ts with
  | nil => exact Nat.zero_testBit j
  | cons t ts ih => rw [touches, ← ih, ← Term.uses_eq]; exact Nat.testBit_or ..

/-- Does the comparison depend on none of these choices? -/
def quiet (seen : Nat) (r : Row) : Bool := Nat.beq (Nat.land (uses r.rest) seen) 0

theorem quiet_all {seen : Nat} {rs : List Row} (h : rs.all (quiet seen) = true) {j : Nat}
    (hj : seen.testBit j = true) : anyTouches j rs = false := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have z := congrArg (Nat.testBit · j) (Nat.eq_of_beq_eq_true h.1)
    have z : (uses r.rest &&& seen).testBit j = Nat.testBit 0 j := z
    rw [Nat.testBit_and, hj, Bool.and_true, uses_eq, Nat.zero_testBit] at z
    simp only [anyTouches, z, ih h.2, Bool.or_false]

/-- Each list of comparisons waits for one choice and depends on none before it. -/
def waits : Nat → Box → List (List Row) → Bool
  | seen, [], later => later.all fun rs => rs.all (quiet seen)
  | seen, (j, _) :: box, later =>
    (later.headD []).all (quiet seen) && waits (Nat.lor seen (Nat.pow 2 j)) box later.tail

theorem headD_flatten {β : Type} (l : List (List β)) : l.headD [] ++ l.tail.flatten = l.flatten := by
  cases l <;> rfl

theorem waits_quiet {box : Box} : ∀ {seen : Nat} {later : List (List Row)}, waits seen box later = true →
    ∀ {j : Nat}, seen.testBit j = true → anyTouches j later.flatten = false := by
  induction box with
  | nil =>
    intro seen later h j hj
    induction later with
    | nil => rfl
    | cons rs later ih =>
      simp only [waits, List.all_cons, Bool.and_eq_true] at h
      rw [List.flatten_cons, anyTouches_append, quiet_all h.1 hj, Bool.false_or]
      exact ih h.2
  | cons c box ih =>
    intro seen later h j hj
    simp only [waits, Bool.and_eq_true] at h
    rw [← headD_flatten, anyTouches_append, quiet_all h.1 hj, Bool.false_or]
    refine ih h.2 ?_
    show (seen ||| 2 ^ c.1).testBit j = true
    rw [Nat.testBit_or, hj, Bool.true_or]

/-- Cut a list after so many items each time. -/
def cut {β : Type} : List Nat → List β → List (List β)
  | [], l => [l]
  | n :: ns, l => l.take n :: cut ns (l.drop n)

theorem cut_flatten {β : Type} : ∀ (ns : List Nat) (l : List β), (cut ns l).flatten = l := by
  intro ns
  induction ns with
  | nil => intro l; simp [cut]
  | cons n ns ih => intro l; rw [cut, List.flatten_cons, ih, List.take_append_drop]

/-- Apply one choice to every comparison that mentions it. Stop after the last one. -/
noncomputable abbrev advance {α : Type} (stop : α) (j : Nat) (v : Int) (box : Box) :
    List Row → (List Row → α) → α
  | [], k => k []
  | r :: rs, k =>
    match touches j r.rest with
    | false => advance stop j v box rs fun rs => k (r :: rs)
    | true => take j v r.sum r.rest fun p rest =>
      match rest, anyTouches j rs with
      | [], false => finish stop r.rel p (k rs)
      | [], true => finish stop r.rel p (advance stop j v box rs k)
      | t :: ts, false => carry stop r.rel p (reach box box (t :: ts)) fun p =>
          k (⟨r.rel, p, t :: ts⟩ :: rs)
      | t :: ts, true => carry stop r.rel p (reach box box (t :: ts)) fun p =>
          advance stop j v box rs fun rs => k (⟨r.rel, p, t :: ts⟩ :: rs)

theorem advance_spec {α : Type} (stop : α) (j : Nat) (v : Int) (box : Box) (rows : List Row) :
    ((∀ k : List Row → α, advance stop j v box rows k = stop) ∧
      ∀ x, Fits box x → rows.all (Row.holds (set x j v)) = false) ∨
    ∃ rows', (∀ k : List Row → α, advance stop j v box rows k = k rows') ∧
      ∀ x, Fits box x → rows.all (Row.holds (set x j v)) = rows'.all (Row.holds x) := by
  induction rows with
  | nil => exact .inr ⟨[], fun _ => rfl, fun _ _ => rfl⟩
  | cons r rs ih =>
    cases ht : touches j r.rest with
    | false =>
      have same : ∀ x, Row.holds (set x j v) r = Row.holds x r := fun x => by
        simp [Row.holds, value_set ht]
      rcases ih with ⟨hk, hx⟩ | ⟨rs', hk, hx⟩
      · exact .inl ⟨fun k => by simp [advance, ht, hk], fun x fx => by simp [hx x fx]⟩
      · exact .inr ⟨r :: rs', fun k => by simp [advance, ht, hk], fun x fx => by
          simp only [List.all_cons, same, hx x fx]⟩
    | true =>
      -- What follows the last change stays as it is.
      have ih : ((∀ k : List Row → α, (match anyTouches j rs with
            | false => k rs | true => advance stop j v box rs k) = stop) ∧
          ∀ x, Fits box x → rs.all (Row.holds (set x j v)) = false) ∨
          ∃ rs', (∀ k : List Row → α, (match anyTouches j rs with
            | false => k rs | true => advance stop j v box rs k) = k rs') ∧
          ∀ x, Fits box x → rs.all (Row.holds (set x j v)) = rs'.all (Row.holds x) := by
        cases hs : anyTouches j rs with
        | false => exact .inr ⟨rs, fun _ => rfl, fun x _ => all_set hs x v⟩
        | true => exact ih
      obtain ⟨p, rest, hp, hv⟩ := take_spec (α := α) j v r.rest r.sum
      have same : ∀ x, Row.holds (set x j v) r = r.rel.holds (p + value x rest) := fun x => by
        simp [Row.holds, hv]
      cases rest with
      | nil =>
        have step : ∀ k : List Row → α, advance stop j v box (r :: rs) k =
            finish stop r.rel p (match anyTouches j rs with
              | false => k rs | true => advance stop j v box rs k) := fun k => by
          simp only [advance, ht, hp]; cases anyTouches j rs <;> rfl
        have same' : ∀ x, Row.holds (set x j v) r = r.rel.holds p := fun x => by
          rw [same]; simp [value]
        cases hh : r.rel.holds p with
        | false =>
          exact .inl ⟨fun k => by simp [step, finish_eq, hh], fun x _ => by simp [same', hh]⟩
        | true =>
          rcases ih with ⟨hk, hx⟩ | ⟨rs', hk, hx⟩
          · exact .inl ⟨fun k => by rw [step, hk, finish_eq]; simp, fun x fx => by simp [hx x fx]⟩
          · exact .inr ⟨rs', fun k => by rw [step, hk, finish_eq, hh]; rfl, fun x fx => by
              simp only [List.all_cons, same', hh, hx x fx, Bool.true_and]⟩
      | cons t ts =>
        have step : ∀ k : List Row → α, advance stop j v box (r :: rs) k =
            carry stop r.rel p (reach box box (t :: ts)) fun p => match anyTouches j rs with
              | false => k (⟨r.rel, p, t :: ts⟩ :: rs)
              | true => advance stop j v box rs fun rs => k (⟨r.rel, p, t :: ts⟩ :: rs) := fun k => by
          simp only [advance, ht, hp]; cases anyTouches j rs <;> rfl
        rcases carry_spec stop r.rel p (reach box box (t :: ts)) with ⟨hc, hz⟩ | ⟨q, hc, hz⟩
        · exact .inl ⟨fun k => by rw [step, hc], fun x fx => by
            simp [same, hz (value x (t :: ts)) fun a b e => reach_spec fx (fun _ m => m) e]⟩
        · rcases ih with ⟨hk, hx⟩ | ⟨rs', hk, hx⟩
          · exact .inl ⟨fun k => by rw [step, hc]; exact hk fun rs => k (⟨r.rel, q, t :: ts⟩ :: rs), fun x fx => by simp [hx x fx]⟩
          · exact .inr ⟨⟨r.rel, q, t :: ts⟩ :: rs', fun k => by rw [step, hc]; exact hk fun rs => k (⟨r.rel, q, t :: ts⟩ :: rs), fun x fx => by
              simp only [List.all_cons, same, hx x fx,
                hz (value x (t :: ts)) fun a b e => reach_spec fx (fun _ m => m) e]
              rfl⟩

/-- A number for every integer, each its own. -/
def code : Int → Nat
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

theorem code_inj {a b : Int} : code a = code b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  cases a <;> cases b <;> simp only [code] at h <;> first | omega | (congr 1; omega)

/-- Choices that all differ: the codes taken so far, and who still has to choose. -/
structure Group where
  used : Nat
  rest : List Nat

def Group.Holds (x : Point) (g : Group) : Prop :=
  (g.rest.map x).Nodup ∧ ∀ i ∈ g.rest, g.used.testBit (code (x i)) = false

instance (x : Point) (g : Group) : Decidable (g.Holds x) :=
  inferInstanceAs (Decidable ((g.rest.map x).Nodup ∧ ∀ i ∈ g.rest, g.used.testBit (code (x i)) = false))

noncomputable def forceNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  @Nat.rec (fun _ => α) (f 0) (fun k _ => f (Nat.succ k)) n

theorem forceNat_eq {α : Type} (n : Nat) (f : Nat → α) : forceNat n f = f n := by cases n <;> rfl

/-- One digit of `used`, read in operations that the kernel evaluates at once. -/
def taken (used k : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight used k) 1) 1

theorem taken_eq (used k : Nat) : taken used k = used.testBit k := by
  have : used.testBit k = decide (used >>> k % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rw [this, Bool.eq_iff_iff, decide_eq_true_iff, taken, Nat.beq_eq]
  exact Nat.and_one_is_mod (used >>> k) ▸ Iff.rfl

/-- Take a value that nobody has taken yet, or stop. -/
noncomputable def apart {α : Type} (stop : α) (used : Nat) (v : Int) (go : Nat → α) : α :=
  pass (forceNat (Nat.lor used (Nat.shiftLeft 1 (code v))) go) (taken used (code v)) stop
/-- The last one to choose. -/
noncomputable def free {α : Type} (stop : α) (used : Nat) (v : Int) (go : α) : α :=
  pass go (taken used (code v)) stop

theorem Group.holds_set {j : Nat} {g : Group} (hj : j ∈ g.rest) (nd : g.rest.Nodup) (x : Point) (v : Int) :
    g.Holds (set x j v) ↔ g.used.testBit (code v) = false ∧
      Group.Holds x ⟨g.used ||| 1 <<< code v, g.rest.erase j⟩ := by
  have p := List.perm_cons_erase hj
  have at_j : set x j v j = v := by simp [set]
  have at_i : ∀ i ∈ g.rest.erase j, set x j v i = x i := fun i hi => by
    have : i ≠ j := ((nd.mem_erase_iff).mp hi).1
    have : Nat.beq i j = false := by
      cases h : Nat.beq i j with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true h) this
    simp [set, this]
  have map : (g.rest.erase j).map (set x j v) = (g.rest.erase j).map x := List.map_congr_left at_i
  have bits : ∀ i, (g.used ||| 1 <<< code v).testBit (code (x i)) = false ↔
      g.used.testBit (code (x i)) = false ∧ v ≠ x i := fun i => by
    rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_false_iff,
      decide_eq_false_iff_not, code_inj]
  simp only [Group.Holds, (p.map _).nodup_iff, List.map_cons, map, at_j, List.nodup_cons,
    List.mem_map, not_exists, not_and]
  constructor
  · rintro ⟨⟨new, rest⟩, old⟩
    refine ⟨by simpa [at_j] using old j hj, rest, fun i hi => (bits i).mpr ⟨?_, fun e => new i hi e.symm⟩⟩
    rw [← at_i i hi]; exact old i (List.mem_of_mem_erase hi)
  · rintro ⟨free, rest, old⟩
    refine ⟨⟨fun i hi e => ((bits i).mp (old i hi)).2 e.symm, rest⟩, fun i hi => ?_⟩
    rcases List.mem_cons.mp (p.mem_iff.mp hi) with rfl | hi
    · rwa [at_j]
    · rw [at_i i hi]; exact ((bits i).mp (old i hi)).1

theorem Group.holds_off {j : Nat} {g : Group} (hj : j ∉ g.rest) (x : Point) (v : Int) :
    g.Holds (set x j v) ↔ g.Holds x := by
  have at_i : ∀ i ∈ g.rest, set x j v i = x i := fun i hi => by
    have : Nat.beq i j = false := by
      cases h : Nat.beq i j with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true h ▸ hi) hj
    simp [set, this]
  have old : (∀ i ∈ g.rest, g.used.testBit (code (set x j v i)) = false) ↔
      ∀ i ∈ g.rest, g.used.testBit (code (x i)) = false :=
    ⟨fun h i hi => at_i i hi ▸ h i hi, fun h i hi => (at_i i hi).symm ▸ h i hi⟩
  simp only [Group.Holds, List.map_congr_left at_i, old]

/-- Apply one choice to every group that it belongs to. -/
noncomputable abbrev settle {α : Type} (stop : α) (j : Nat) (v : Int) :
    List Group → (List Group → α) → α
  | [], k => k []
  | g :: gs, k =>
    match g.rest.contains j, g.rest.erase j with
    | false, _ => settle stop j v gs fun gs => k (g :: gs)
    | true, [] => free stop g.used v (settle stop j v gs k)
    | true, i :: is => apart stop g.used v fun used =>
        settle stop j v gs fun gs => k (⟨used, i :: is⟩ :: gs)

def Proper (gs : List Group) : Prop := ∀ g ∈ gs, g.rest.Nodup

theorem settle_spec {α : Type} (stop : α) (j : Nat) (v : Int) (groups : List Group) (nd : Proper groups) :
    ((∀ k : List Group → α, settle stop j v groups k = stop) ∧
      ∀ x, groups.all (fun g => g.Holds (set x j v)) = false) ∨
    ∃ groups', (∀ k : List Group → α, settle stop j v groups k = k groups') ∧ Proper groups' ∧
      ∀ x, groups.all (fun g => g.Holds (set x j v)) = groups'.all (fun g => g.Holds x) := by
  induction groups with
  | nil => exact .inr ⟨[], fun _ => rfl, nd, fun _ => rfl⟩
  | cons g gs ih =>
    have ih := ih fun h m => nd h (.tail _ m)
    have ndg := nd g (.head _)
    have proper : ∀ {g gs}, g.rest.Nodup → Proper gs → Proper (g :: gs) := fun hg hp h m => by
      rcases List.mem_cons.mp m with rfl | m
      · exact hg
      · exact hp h m
    cases hj : g.rest.contains j with
    | false =>
      have same : ∀ x, g.Holds (set x j v) ↔ g.Holds x := fun x =>
        Group.holds_off (by simpa using hj) x v
      rcases ih with ⟨hk, hx⟩ | ⟨gs', hk, hp, hx⟩
      · exact .inl ⟨fun k => by simp only [settle, hj, hk], fun x => by simp [hx x]⟩
      · exact .inr ⟨g :: gs', fun k => by simp only [settle, hj, hk], proper ndg hp,
          fun x => by simp only [List.all_cons, same, hx x]⟩
    | true =>
      have step := fun x => Group.holds_set (by simpa using hj) ndg x v
      cases hu : g.used.testBit (code v) with
      | true =>
        refine .inl ⟨fun k => ?_, fun x => ?_⟩
        · cases he : g.rest.erase j <;> simp only [settle, hj, he, free, apart, pass_eq, taken_eq, hu, Bool.cond_true]
        · simp [step, hu]
      | false =>
        have nde := ndg.erase j
        cases he : g.rest.erase j with
        | nil =>
          have holds : ∀ x, g.Holds (set x j v) := fun x => (step x).mpr ⟨hu, by simp [he, Group.Holds]⟩
          rcases ih with ⟨hk, hx⟩ | ⟨gs', hk, hp, hx⟩
          · exact .inl ⟨fun k => by simp only [settle, hj, he, free, pass_eq, taken_eq, hu, hk, Bool.cond_false], fun x => by simp [hx x]⟩
          · exact .inr ⟨gs', fun k => by simp only [settle, hj, he, free, pass_eq, taken_eq, hu, hk, Bool.cond_false], hp,
              fun x => by simp [holds, hx x]⟩
        | cons i is =>
          rw [he] at nde
          have same : ∀ x, g.Holds (set x j v) ↔ Group.Holds x ⟨g.used ||| 1 <<< code v, i :: is⟩ :=
            fun x => by rw [step, he]; simp [hu]
          rcases ih with ⟨hk, hx⟩ | ⟨gs', hk, hp, hx⟩
          · exact .inl ⟨fun k => by simp only [settle, hj, he, apart, pass_eq, taken_eq, hu, forceNat_eq, hk, Bool.cond_false],
              fun x => by simp [hx x]⟩
          · exact .inr ⟨⟨g.used ||| 1 <<< code v, i :: is⟩ :: gs',
              fun k => by simp only [settle, hj, he, apart, pass_eq, taken_eq, hu, forceNat_eq, hk, Bool.cond_false]; rfl,
              proper nde hp,
              fun x => by simp only [List.all_cons, same, hx x]⟩

/-- How to summarize the values of all continuations. `over` is `join` along a list. -/
structure Summary (α : Type) where
  none : α
  one : Int → α
  join : α → α → α
  shift : Int → α → α
  over : List Int → (Int → α) → α
  over_eq : ∀ d f, over d f = d.foldr (fun v a => join (f v) a) none
  none_join : ∀ a, join none a = a
  join_comm : ∀ a b, join a b = join b a
  join_assoc : ∀ a b c, join (join a b) c = join a (join b c)
  shift_none : ∀ z, shift z none = none
  shift_one : ∀ z a, shift z (one a) = one (z + a)
  shift_join : ∀ z a b, shift z (join a b) = join (shift z a) (shift z b)

namespace Summary
variable {α : Type} (s : Summary α)

def of (l : List Int) : α := l.foldr (fun z a => s.join (s.one z) a) s.none

theorem of_append (l m : List Int) : s.of (l ++ m) = s.join (s.of l) (s.of m) := by
  induction l with
  | nil => simp [of, s.none_join]
  | cons z l ih => simp only [of, List.cons_append, List.foldr_cons] at ih ⊢; rw [ih, s.join_assoc]

theorem of_flatMap (d : List Int) (f : Int → List Int) :
    s.of (d.flatMap f) = s.over d fun v => s.of (f v) := by
  rw [s.over_eq]
  induction d with
  | nil => rfl
  | cons v d ih => simp only [List.flatMap_cons, of_append, List.foldr_cons, ih]

theorem of_map (z : Int) (l : List Int) : s.of (l.map (z + ·)) = s.shift z (s.of l) := by
  induction l with
  | nil => simp [of, s.shift_none]
  | cons a l ih => simp only [of, List.map_cons, List.foldr_cons] at ih ⊢; rw [ih, s.shift_join, s.shift_one]

theorem of_perm {l m : List Int} (h : l.Perm m) : s.of l = s.of m := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [of, List.foldr_cons] at ih ⊢; rw [ih]
  | swap a b l =>
    simp only [of, List.foldr_cons]
    rw [← s.join_assoc, ← s.join_assoc, s.join_comm (s.one b)]
  | trans _ _ h h' => exact h.trans h'

end Summary

/-- The values of `f` at every way to make the choices, listed one by one. -/
def points {β : Type} : Box → (Point → List β) → List β
  | [], f => f zero
  | (j, d) :: box, f => d.flatMap fun v => points box fun x => f (set x j v)

theorem points_congr {β : Type} {box : Box} : (box.map (·.1)).Nodup → ∀ {f g : Point → List β},
    (∀ x, Fits box x → f x = g x) → points box f = points box g := by
  induction box with
  | nil => intro _ f g h; exact h zero fun _ m => by cases m
  | cons c box ih =>
    obtain ⟨j, d⟩ := c
    intro nd f g h
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [points, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun v hv => ih nd.2 fun x hx => h _ fun c hc => ?_
    simp only [set]
    rcases List.mem_cons.mp hc with rfl | hc
    · simpa using hv
    · cases hj : Nat.beq c.1 j with
      | true => exact absurd (List.mem_map_of_mem hc) (Nat.eq_of_beq_eq_true hj ▸ nd.1)
      | false => exact hx c hc

theorem points_nil {β : Type} (box : Box) : points (β := β) box (fun _ => []) = [] := by
  induction box with
  | nil => rfl
  | cons c box ih => obtain ⟨j, d⟩ := c; simp [points, ih]

theorem points_map {β γ : Type} (box : Box) (g : β → γ) : ∀ f : Point → List β,
    points box (fun x => (f x).map g) = (points box f).map g := by
  induction box with
  | nil => intro f; rfl
  | cons c box ih => obtain ⟨j, d⟩ := c; intro f; simp only [points, ih, List.map_flatMap]

/-- Conditions of another kind, and what earlier choices leave of them. -/
structure Extra where
  State : Type
  Good : State → Prop
  Holds : Point → State → Bool
  step {α : Type} : α → Nat → Int → State → (State → α) → α
  spec {α : Type} (stop : α) (j : Nat) (v : Int) (e : State) : Good e →
    ((∀ k : State → α, step stop j v e k = stop) ∧ ∀ x, Holds (set x j v) e = false) ∨
    ∃ e', (∀ k : State → α, step stop j v e k = k e') ∧ Good e' ∧ ∀ x, Holds (set x j v) e = Holds x e'

def plain : Extra where
  State := Unit
  Good _ := True
  Holds _ _ := true
  step _ _ _ e k := k e
  spec _ _ _ e _ := .inr ⟨e, fun _ => rfl, trivial, fun _ => rfl⟩

/-- What earlier choices leave of a question. -/
abbrev Rest (e : Extra) (α : Type) := List Group → List Row → e.State → Int → Sum → α

/-- Nothing is left to choose. -/
noncomputable abbrev done {α : Type} (e : Extra) (s : Summary α) : Rest e α := fun groups rows more base gain =>
  cond (groups.all (fun g => g.Holds zero) && rows.all (Row.holds zero) && e.Holds zero more)
    (s.one (base + value zero gain)) s.none

/-- The table. Equal arguments give equal results, so each entry is computed once.
A comparison enters with the first choice that it mentions. -/
noncomputable abbrev ways {α : Type} (e : Extra) (s : Summary α) (last : Rest e α) :
    Box → List (List Row) → Rest e α
  | [], later, groups, rows, more, base, gain => last groups (rows ++ later.flatten) more base gain
  | (j, d) :: box, later, groups, rows, more, base, gain => s.over d fun v =>
    settle s.none j v groups fun groups =>
      advance s.none j v box (List.append (later.headD []) rows) fun rows =>
        e.step s.none j v more fun more => match touches j gain with
          | false => ways e s last box later.tail groups rows more base gain
          | true => take j v 0 gain fun p gain => s.shift p (ways e s last box later.tail groups rows more base gain)

def body (e : Extra) (groups : List Group) (rows : List Row) (more : e.State) (base : Int) (gain : Sum)
    (x : Point) : List Int :=
  cond (groups.all (fun g => g.Holds x) && rows.all (Row.holds x) && e.Holds x more) [base + value x gain] []

/-- `last` summarizes the choices of `tail`. -/
def Ends {α : Type} (e : Extra) (s : Summary α) (last : Rest e α) (tail : Box) : Prop :=
  ∀ groups, Proper groups → ∀ rows more, e.Good more → ∀ base gain,
    s.of (points tail (body e groups rows more base gain)) = last groups rows more base gain

theorem ends {α : Type} (e : Extra) (s : Summary α) : Ends e s (done e s) [] := by
  intro groups _ rows more _ base gain
  simp only [points, body, done]
  cases (groups.all (fun g => g.Holds zero) && rows.all (Row.holds zero) && e.Holds zero more)
  · rfl
  · simp only [Bool.cond_true, Summary.of, List.foldr_cons, List.foldr_nil]; rw [s.join_comm, s.none_join]

theorem of_points {α : Type} (e : Extra) (s : Summary α) {last : Rest e α} {tail : Box}
    (fin : Ends e s last tail) (box : Box) : ((box ++ tail).map (·.1)).Nodup →
    ∀ {seen later}, waits seen box later = true → ∀ groups, Proper groups → ∀ rows more, e.Good more →
      ∀ base gain, s.of (points (box ++ tail) (body e groups (rows ++ later.flatten) more base gain)) =
        ways e s last box later groups rows more base gain := by
  induction box with
  | nil => intro _ seen later _ groups h rows more good base gain; exact fin groups h _ more good base gain
  | cons c box ih =>
    obtain ⟨j, d⟩ := c
    intro nd seen later wait groups ndg rows more good base gain
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at nd
    simp only [waits, Bool.and_eq_true] at wait
    have sub : ∀ {x}, Fits (box ++ tail) x → Fits box x := fun fx c hc => fx c (List.mem_append_left _ hc)
    rw [List.cons_append, points, s.of_flatMap, ways]
    congr 1; funext v
    -- What waits for a later choice does not notice this one.
    have deal : ∀ x, (rows ++ later.flatten).all (Row.holds (set x j v)) =
        ((List.append (later.headD []) rows).all (Row.holds (set x j v)) &&
          later.tail.flatten.all (Row.holds x)) := fun x => by
      have bit : (Nat.lor seen (Nat.pow 2 j)).testBit j = true := by
        show (seen ||| 2 ^ j).testBit j = true
        rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true]
      rw [← all_set (waits_quiet wait.2 bit) x v, ← headD_flatten later]
      show _ = ((later.headD [] ++ rows).all _ && _)
      simp only [List.all_append]
      cases rows.all (Row.holds (set x j v)) <;> cases (later.headD []).all (Row.holds (set x j v)) <;> rfl
    rcases settle_spec s.none j v groups ndg with ⟨hk, hx⟩ | ⟨groups', hk, ndg', hg⟩
    · rw [hk, points_congr nd.2 (g := fun _ => []) fun x _ => by
        simp only [body, hx x, Bool.false_and, Bool.cond_false], points_nil]; rfl
    rw [hk]
    rcases advance_spec s.none j v box (List.append (later.headD []) rows) with ⟨hk, hx⟩ | ⟨rows', hk, hr⟩
    · rw [hk, points_congr nd.2 (g := fun _ => []) fun x fx => by
        simp only [body, deal, hx x (sub fx), Bool.and_false, Bool.false_and, Bool.cond_false], points_nil]; rfl
    rw [hk]
    rcases e.spec s.none j v more good with ⟨hk, hx⟩ | ⟨more', hk, good', hx⟩
    · rw [hk, points_congr nd.2 (g := fun _ => []) fun x _ => by
        simp only [body, hx x, Bool.and_false, Bool.cond_false], points_nil]; rfl
    rw [hk]
    cases ht : touches j gain with
    | false =>
      rw [points_congr nd.2 (g := body e groups' (rows' ++ later.tail.flatten) more' base gain) fun x fx => by
        simp only [body, hg x, deal, hr x (sub fx), hx x, value_set ht, List.all_append], ih nd.2 wait.2 _ ndg' _ _ good']
    | true =>
      obtain ⟨p, gain', hp, hv⟩ := take_spec (α := α) j v gain 0
      rw [points_congr nd.2 (g := fun x =>
          (body e groups' (rows' ++ later.tail.flatten) more' base gain' x).map (p + ·)) fun x fx => by
        have := hv x
        simp only [body, hg x, deal, hr x (sub fx), hx x, ← List.all_append]
        cases (groups'.all (fun g => g.Holds x) && (rows' ++ later.tail.flatten).all (Row.holds x) &&
          e.Holds x more')
        · rfl
        · simp only [Bool.cond_true, List.map_cons, List.map_nil, List.cons.injEq, and_true]; omega,
        points_map, s.of_map, ih nd.2 wait.2 _ ndg' _ _ good']
      simp only [hp]

theorem flatMap_perm {d : List Int} {f g : Int → List Int} (h : ∀ v ∈ d, (f v).Perm (g v)) :
    (d.flatMap f).Perm (d.flatMap g) := by
  induction d with
  | nil => exact .refl _
  | cons v d ih =>
    simp only [List.flatMap_cons]
    exact (h v (by simp)).append (ih fun w hw => h w (by simp [hw]))

theorem flatMap_append_perm (d : List Int) (f g : Int → List Int) :
    (d.flatMap fun v => f v ++ g v).Perm (d.flatMap f ++ d.flatMap g) := by
  induction d with
  | nil => exact .refl _
  | cons v d ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    refine .append_left _ (((ih.append_left _).trans ?_))
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem flatMap_swap (d e : List Int) (f : Int → Int → List Int) :
    (d.flatMap fun v => e.flatMap fun w => f v w).Perm (e.flatMap fun w => d.flatMap fun v => f v w) := by
  induction d with
  | nil => simp
  | cons v d ih =>
    simp only [List.flatMap_cons]
    exact (ih.append_left _).trans (flatMap_append_perm e _ _).symm

theorem set_comm {i j : Nat} (h : i ≠ j) (x : Point) (v w : Int) :
    set (set x i v) j w = set (set x j w) i v := by
  funext k
  simp only [set]
  cases hi : Nat.beq k i <;> cases hj : Nat.beq k j <;> simp
  exact absurd ((Nat.eq_of_beq_eq_true hi).symm.trans (Nat.eq_of_beq_eq_true hj)) h

/-- The order of the choices does not matter. -/
theorem points_perm {a b : Box} (h : a.Perm b) (nd : (a.map (·.1)).Nodup) :
    ∀ f : Point → List Int, (points a f).Perm (points b f) := by
  induction h with
  | nil => intro f; exact .refl _
  | cons c _ ih =>
    intro f
    simp only [List.map_cons, List.nodup_cons] at nd
    exact flatMap_perm fun v _ => ih nd.2 _
  | swap c e l =>
    intro f
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at nd
    simp only [points]
    refine (flatMap_swap _ _ _).trans ?_
    simp only [set_comm (Ne.symm nd.1.1)]
    exact .refl _
  | trans h _ ih ih' => intro f; exact (ih nd f).trans (ih' ((h.map _).nodup_iff.mp nd) f)

/-- Read `c * t` as a sum of terms, in the order they are written. -/
def linear (c : Int) : Term → Int × Sum → Int × Sum
  | .num z, (p, ts) => (p + c * z, ts)
  | .bin .add a b, s => linear c a (linear c b s)
  | .bin .sub a b, s => linear c a (linear (-c) b s)
  | .bin .mul (.num k) b, s => linear (c * k) b s
  | t, (p, ts) => (p, (c, t) :: ts)

theorem linear_eq (x : Point) (t : Term) : ∀ c s,
    (linear c t s).1 + value x (linear c t s).2 = s.1 + value x s.2 + c * t.eval x := by
  have rest : ∀ (c : Int) (t : Term) (s : Int × Sum),
      s.1 + value x ((c, t) :: s.2) = s.1 + value x s.2 + c * t.eval x := by
    intro c t s; simp only [value]; omega
  induction t with
  | num z => intro c s; obtain ⟨p, ts⟩ := s; simp only [linear, Term.eval]; omega
  | val | var | pow | look => intro c s; exact rest c _ s
  | bin op a b ha hb =>
    intro c s
    cases op with
    | add => simp only [linear, ha, hb, Term.eval, Bin.eval, Int.mul_add]; omega
    | sub => simp only [linear, ha, hb, Term.eval, Bin.eval, Int.mul_sub, Int.neg_mul]; omega
    | mul =>
      cases a with
      | num k => simp only [linear, hb, Term.eval, Bin.eval, Int.mul_assoc]
      | _ => exact rest c _ s
    | _ => exact rest c _ s

inductive Cmp where | eq | ne | lt | le | gt | ge

/-- One condition of the question, as written. -/
structure Test where
  left : Term
  cmp : Cmp
  right : Term

def Test.Holds (x : Point) : Test → Prop
  | ⟨a, .eq, b⟩ => a.eval x = b.eval x
  | ⟨a, .ne, b⟩ => a.eval x ≠ b.eval x
  | ⟨a, .lt, b⟩ => a.eval x < b.eval x
  | ⟨a, .le, b⟩ => a.eval x ≤ b.eval x
  | ⟨a, .gt, b⟩ => a.eval x > b.eval x
  | ⟨a, .ge, b⟩ => a.eval x ≥ b.eval x

instance (x : Point) : (t : Test) → Decidable (t.Holds x)
  | ⟨a, .eq, b⟩ => inferInstanceAs (Decidable (a.eval x = b.eval x))
  | ⟨a, .ne, b⟩ => inferInstanceAs (Decidable (a.eval x ≠ b.eval x))
  | ⟨a, .lt, b⟩ => inferInstanceAs (Decidable (a.eval x < b.eval x))
  | ⟨a, .le, b⟩ => inferInstanceAs (Decidable (a.eval x ≤ b.eval x))
  | ⟨a, .gt, b⟩ => inferInstanceAs (Decidable (a.eval x > b.eval x))
  | ⟨a, .ge, b⟩ => inferInstanceAs (Decidable (a.eval x ≥ b.eval x))

def Test.row : Test → Row
  | ⟨a, .eq, b⟩ => go .eq 0 a b
  | ⟨a, .ne, b⟩ => go .ne 0 a b
  | ⟨a, .lt, b⟩ => go .le 1 a b
  | ⟨a, .le, b⟩ => go .le 0 a b
  | ⟨a, .gt, b⟩ => go .le 1 b a
  | ⟨a, .ge, b⟩ => go .le 0 b a
where go (rel : Rel) (z : Int) (a b : Term) : Row :=
  let s := linear 1 a (linear (-1) b (z, []))
  ⟨rel, s.1, s.2⟩

theorem Test.row_holds (x : Point) (t : Test) : t.row.holds x = decide (t.Holds x) := by
  have go : ∀ rel z (a b : Term),
      (Test.row.go rel z a b).holds x = rel.holds (z + a.eval x - b.eval x) := by
    intro rel z a b
    simp only [Test.row.go, Row.holds, linear_eq, value]; congr 1; omega
  obtain ⟨a, c, b⟩ := t
  cases c <;> simp only [Test.row, go, Rel.holds, Test.Holds, ← decide_not] <;> congr 1 <;> apply propext <;> omega

/-- The list if the condition holds, else nothing. -/
def only {β : Type} (p : Prop) [Decidable p] (l : List β) : List β := if p then l else []

/-- The list if all tests hold, else nothing. -/
def kept {β : Type} (x : Point) (l : List β) : List Test → List β
  | [] => l
  | t :: ts => only (t.Holds x) (kept x l ts)

/-- The list if the choices of each group all differ, else nothing. -/
def parted {β : Type} (x : Point) (l : List β) : List (List Nat) → List β
  | [] => l
  | g :: gs => only ((g.map x).Nodup) (parted x l gs)

/-- The value of `target` at every way to make the choices that passes all tests. -/
def outputs (box : Box) (groups : List (List Nat)) (tests : List Test) (target : Term) : List Int :=
  points box fun x => parted x (kept x [target.eval x] tests) groups

theorem kept_eq {β : Type} (x : Point) (l : List β) (ts : List Test) :
    kept x l ts = cond ((ts.map Test.row).all (Row.holds x)) l [] := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [kept, only, ih, List.map_cons, List.all_cons, Test.row_holds]
    by_cases h : t.Holds x <;> simp [h]

theorem parted_eq {β : Type} (x : Point) (l : List β) (gs : List (List Nat)) :
    parted x l gs = cond ((gs.map (Group.mk 0)).all (fun g => g.Holds x)) l [] := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have : Group.Holds x ⟨0, g⟩ ↔ (g.map x).Nodup := by simp [Group.Holds]
    simp only [parted, only, ih, List.map_cons, List.all_cons, this]
    by_cases h : (g.map x).Nodup <;> simp [h]

noncomputable abbrev entry {α : Type} (e : Extra) (s : Summary α) (last : Rest e α) (order : Box)
    (deal : List Nat) (groups : List (List Nat)) (tests : List Test) (more : e.State) (target : Term) : α :=
  ways e s last order (cut deal (tests.map Test.row)) (groups.map (Group.mk 0)) [] more
    (linear 1 target (0, [])).1 (linear 1 target (0, [])).2

/-- Each choice is made once. So many tests wait for each. -/
def ready (order : Box) (deal : List Nat) (groups : List (List Nat)) (tests : List Test) : Bool :=
  groups.all (fun g => decide g.Nodup) && waits 0 order (cut deal (tests.map Test.row))

/-- The table summarizes every listed output, whatever the order of its choices. -/
theorem table_to {α : Type} (e : Extra) (s : Summary α) {last : Rest e α} {box order tail : Box}
    (fin : Ends e s last tail) (perm : box.Perm (order ++ tail)) (nd : (box.map (·.1)).Nodup) {deal : List Nat}
    {groups : List (List Nat)} {tests : List Test} (h : ready order deal groups tests = true)
    {more : e.State} (good : e.Good more) (target : Term) :
    s.of (points box fun x => cond (e.Holds x more) (parted x (kept x [target.eval x] tests) groups) []) =
      entry e s last order deal groups tests more target := by
  simp only [ready, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have proper : Proper (groups.map (Group.mk 0)) := fun g m => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp m; exact h.1 l hl
  rw [entry, s.of_perm (points_perm perm nd _),
    ← of_points e s fin order ((perm.map _).nodup_iff.mp nd) h.2 _ proper _ _ good, cut_flatten, List.nil_append]
  congr 2; funext x
  have := linear_eq x target 1 (0, [])
  simp only [value, Int.one_mul, Int.add_zero, Int.zero_add] at this
  rw [parted_eq, kept_eq, body, this]
  cases (groups.map (Group.mk 0)).all (fun g => g.Holds x) <;>
    cases (tests.map Test.row).all (Row.holds x) <;> cases e.Holds x more <;> rfl

/-- The same choices in some order. -/
def reorders (box order : Box) (deal : List Nat) (groups : List (List Nat)) (tests : List Test) : Bool :=
  box.isPerm order && decide (box.map (·.1)).Nodup && ready order deal groups tests

theorem table_with {α : Type} (e : Extra) (s : Summary α) {box order : Box} {deal : List Nat}
    {groups : List (List Nat)} {tests : List Test} (h : reorders box order deal groups tests = true)
    {more : e.State} (good : e.Good more) (target : Term) :
    s.of (points box fun x => cond (e.Holds x more) (parted x (kept x [target.eval x] tests) groups) []) =
      entry e s (done e s) order deal groups tests more target := by
  simp only [reorders, Bool.and_eq_true, List.isPerm_iff, decide_eq_true_eq] at h
  exact table_to e s (ends e s) ((List.append_nil order).symm ▸ h.1.1) h.1.2 h.2 good target

theorem table {α : Type} (s : Summary α) {l : List Int} {box order : Box} {deal : List Nat}
    {groups : List (List Nat)} {tests : List Test} {target : Term}
    (reads : l = outputs box groups tests target) (h : reorders box order deal groups tests = true) :
    s.of l = entry plain s (done plain s) order deal groups tests () target :=
  reads ▸ table_with plain s h (more := ()) trivial target

noncomputable def total (d : List Int) (f : Int → Nat) : Nat :=
  @List.rec Int (fun _ => Nat) 0 (fun v _ n => Nat.add (f v) n) d

noncomputable def counting : Summary Nat where
  none := 0
  one _ := 1
  join := Nat.add
  shift _ n := n
  over := total
  over_eq d f := by induction d with | nil => rfl | cons v d ih => simp only [List.foldr_cons, ← ih]; rfl
  none_join := Nat.zero_add
  join_comm := Nat.add_comm
  join_assoc := Nat.add_assoc
  shift_none _ := rfl
  shift_one _ _ := rfl
  shift_join _ _ _ := rfl

theorem of_counting (l : List Int) : counting.of l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [Summary.of, List.foldr_cons] at ih ⊢
    rw [ih]; exact Nat.add_comm _ _

/-- The number of outputs and their sum. -/
noncomputable def sums (d : List Int) (f : Int → Nat × Int) : Nat × Int :=
  @List.rec Int (fun _ => Nat × Int) (0, 0) (fun v _ a => (Nat.add (f v).1 a.1, Int.add (f v).2 a.2)) d

def raise (z : Int) (a : Nat × Int) : Nat × Int := (a.1, Int.add a.2 (Int.mul z (Int.ofNat a.1)))

noncomputable def summing : Summary (Nat × Int) where
  none := (0, 0)
  one z := (1, z)
  join a b := (Nat.add a.1 b.1, Int.add a.2 b.2)
  shift := raise
  over := sums
  over_eq d f := by induction d with | nil => rfl | cons v d ih => simp only [List.foldr_cons, ← ih]; rfl
  none_join a := Prod.ext (Nat.zero_add _) (Int.zero_add _)
  join_comm a b := Prod.ext (Nat.add_comm _ _) (Int.add_comm _ _)
  join_assoc a b c := Prod.ext (Nat.add_assoc _ _ _) (Int.add_assoc _ _ _)
  shift_none z := by simp [raise]
  shift_one z a := by simp [raise, Int.add_comm]
  shift_join z a b := by
    simp only [raise, Nat.add_eq, Int.add_def, Int.mul_def, Int.ofNat_eq_natCast, Prod.mk.injEq, true_and,
      Int.natCast_add, Int.mul_add]
    omega

theorem of_summing (l : List Int) : summing.of l = (l.length, l.sum) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [Summary.of, List.foldr_cons] at ih ⊢
    rw [ih]; exact Prod.ext (Nat.add_comm _ _) (List.sum_cons).symm

/-- The better of two values: the larger one if `up`, else the smaller one. -/
noncomputable def better (up : Bool) (a b : Option Int) : Option Int :=
  @Option.rec Int (fun _ => Option Int) b (fun u => @Option.rec Int (fun _ => Option Int) (some u)
    (fun v => force (cond (leb u v) (cond up v u) (cond up u v)) some) b) a

noncomputable def best (up : Bool) (d : List Int) (f : Int → Option Int) : Option Int :=
  @List.rec Int (fun _ => Option Int) none (fun v _ a => better up (f v) a) d

noncomputable def lift (z : Int) (a : Option Int) : Option Int :=
  @Option.rec Int (fun _ => Option Int) none (fun u => some (Int.add z u)) a

theorem better_some (up : Bool) (u v : Int) :
    better up (some u) (some v) = some (cond up (max u v) (min u v)) := by
  simp only [better, force_eq, leb_eq]
  cases up <;> by_cases h : u ≤ v <;> simp [h] <;> omega

theorem better_none (up : Bool) (u : Int) : better up (some u) none = some u := rfl

theorem lift_some (z u : Int) : lift z (some u) = some (z + u) := rfl

noncomputable def extreme (up : Bool) : Summary (Option Int) where
  none := none
  one := some
  join := better up
  shift := lift
  over := best up
  over_eq d f := by induction d with | nil => rfl | cons v d ih => simp only [List.foldr_cons, ← ih]; rfl
  none_join _ := rfl
  join_comm a b := by
    cases a <;> cases b <;> try rfl
    simp only [better_some, Int.max_comm, Int.min_comm]
  join_assoc a b c := by
    cases a <;> cases b <;> cases c <;> try rfl
    · simp only [better_some, better_none]
    · simp only [better_some, Option.some.injEq]
      cases up <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
  shift_none _ := rfl
  shift_one _ _ := rfl
  shift_join z a b := by
    cases a <;> cases b <;> try rfl
    simp only [lift_some, better_some, Option.some.injEq]
    cases up <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

theorem of_extreme (up : Bool) : ∀ (l : List Int) (m : Int), (extreme up).of l = some m →
    m ∈ l ∧ ∀ a ∈ l, cond up (a ≤ m) (m ≤ a) := by
  intro l
  induction l with
  | nil => intro m h; have h : none = some m := h; cases h
  | cons a l ih =>
    intro m h
    have h : better up (some a) ((extreme up).of l) = some m := h
    cases hl : (extreme up).of l with
    | none =>
      have : l = [] := by
        cases l with
        | nil => rfl
        | cons b l =>
          have hl : better up (some b) ((extreme up).of l) = none := hl
          cases hm : (extreme up).of l with
          | none => rw [hm] at hl; cases hl
          | some c => rw [hm, better_some] at hl; cases hl
      subst this
      rw [hl] at h; cases h
      cases up <;> simp
    | some n =>
      rw [hl, better_some] at h
      have ⟨mem, bound⟩ := ih n hl
      cases up <;> simp only [Bool.cond_true, Bool.cond_false, Option.some.injEq] at h bound ⊢ <;>
        refine ⟨?_, fun b hb => ?_⟩
      · rcases Int.le_total a n with e | e
        · rw [show m = a by omega]; simp
        · rw [show m = n by omega]; simp [mem]
      · rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · have := bound b hb; omega
      · rcases Int.le_total a n with e | e
        · rw [show m = n by omega]; simp [mem]
        · rw [show m = a by omega]; simp
      · rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · have := bound b hb; omega

section
variable {l m : List Int}

theorem count {n : Nat} (h : counting.of l = n) : l.length = n :=
  (of_counting l).symm.trans h

theorem total_sum {n : Nat} {z : Int} (h : summing.of l = (n, z)) : l.length = n ∧ l.sum = z :=
  have := (of_summing l).symm.trans h
  ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem largest {z : Int} (h : (extreme true).of l = some z) : z ∈ l ∧ ∀ a ∈ l, a ≤ z :=
  of_extreme true l z h

theorem smallest {z : Int} (h : (extreme false).of l = some z) : z ∈ l ∧ ∀ a ∈ l, z ≤ a :=
  of_extreme false l z h

theorem same {z : Int} (low : z ∈ l ∧ ∀ a ∈ l, z ≤ a) (high : z ∈ l ∧ ∀ a ∈ l, a ≤ z) :
    z ∈ l ∧ ∀ a ∈ l, a = z :=
  ⟨low.1, fun a h => Int.le_antisymm (high.2 a h) (low.2 a h)⟩

theorem nonempty {n : Nat} (h : l.length = n) (hn : n ≠ 0) : l ≠ [] := by
  rintro rfl; exact hn h.symm

theorem ratio {a b : Nat} {q : Rat} (hm : m.length = b) (hl : l.length = a) (hb : b ≠ 0)
    (e : (a : Rat) / b = q) : m ≠ [] ∧ (l.length : Rat) / m.length = q :=
  ⟨nonempty hm hb, by rw [hl, hm, e]⟩

theorem mean {n : Nat} {z : Int} {q : Rat} (h : l.length = n ∧ l.sum = z) (hn : n ≠ 0)
    (e : (z : Rat) / n = q) : l ≠ [] ∧ (l.sum : Rat) / l.length = q :=
  ⟨nonempty h.1 hn, by rw [h.1, h.2, e]⟩

end

end Nietslov.Table
