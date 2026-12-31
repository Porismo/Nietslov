/-! Tables given by rules. The first rule whose condition holds gives an entry,
often from other entries. An exported file states the rules as they are, lists
the entries that the goal needs with their values, and lets the kernel work
out each of them again from entries of a lower level. `certify` proves once
that every table that follows the rules there then has these values. -/
namespace Nietslov.Rules

/-- The whole numbers from `a` to `b`. -/
def upto (a b : Rat) : List Rat := (List.range (b - a + 1).floor.toNat).map fun (k : Nat) => a + (k : Rat)
def total (l : List Rat) : Rat := l.foldl (· + ·) 0
def product (l : List Rat) : Rat := l.foldl (· * ·) 1
def least : List Rat → Rat | [] => 0 | a :: l => l.foldl min a
def largest : List Rat → Rat | [] => 0 | a :: l => l.foldl max a
/-- The remainder of a whole number. -/
def rem (a b : Rat) : Rat := ((a.floor % b.floor : Int) : Rat)
def gcd (a b : Rat) : Rat := ((Nat.gcd a.floor.natAbs b.floor.natAbs : Nat) : Rat)
def lcm (a b : Rat) : Rat := ((Nat.lcm a.floor.natAbs b.floor.natAbs : Nat) : Rat)
def abs (a : Rat) : Rat := if a < 0 then -a else a
def floor (a : Rat) : Rat := (a.floor : Rat)
def ceil (a : Rat) : Rat := -((-a).floor : Rat)
def power (a n : Rat) : Rat :=
  if 0 ≤ n then a ^ n.floor.toNat else (a ^ (-n).floor.toNat)⁻¹
def times1 : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * times1 n
def factorial (a : Rat) : Rat := (times1 a.floor.toNat : Rat)
/-- The number of ways to pick `k` of `n` things. -/
def ways : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => ways n k + ways n (k + 1)
def choose (n k : Rat) : Rat := if k < 0 then 0 else (ways n.floor.toNat k.floor.toNat : Rat)
/-- An exact number, or nothing when a rule cannot be worked out. -/
inductive V where
  | bad
  | int (z : Int)
  | frac (z : Int) (d : Nat)

/-- The number itself. -/
def V.number : V → Rat
  | .bad => 0
  | .int z => z
  | .frac z d => (z : Rat) / (d : Rat)
abbrev cast (key : List Int) : List Rat := key.map fun (z : Int) => (z : Rat)

/-- `v` is right for `r`, or it says nothing. -/
def Is (r : Rat) : V → Prop
  | .bad => True
  | .int z => r = z
  | .frac z d => d ≠ 0 ∧ r = (z : Rat) / (d : Rat)

/-- Evaluate a number before it is used. -/
noncomputable def forceNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  @Nat.rec (fun _ => α) (f 0) (fun k _ => f (Nat.succ k)) n
noncomputable def force {α : Type} (z : Int) (f : Int → α) : α :=
  @Int.rec (fun _ => α) (fun n => forceNat n fun n => f (Int.ofNat n))
    (fun n => forceNat n fun n => f (Int.negSucc n)) z

theorem forceNat_eq {α : Type} (n : Nat) (f : Nat → α) : forceNat n f = f n := by cases n <;> rfl
theorem force_eq {α : Type} (z : Int) (f : Int → α) : force z f = f z := by
  cases z <;> simp [force, forceNat_eq]

noncomputable def leb (a b : Int) : Bool :=
  @Int.rec (fun _ => Bool)
    (fun m => @Int.rec (fun _ => Bool) (fun n => Nat.ble m n) (fun _ => false) b)
    (fun m => @Int.rec (fun _ => Bool) (fun _ => true) (fun n => Nat.ble n m) b) a
noncomputable def eqb (a b : Int) : Bool :=
  @Int.rec (fun _ => Bool)
    (fun m => @Int.rec (fun _ => Bool) (fun n => Nat.beq m n) (fun _ => false) b)
    (fun m => @Int.rec (fun _ => Bool) (fun _ => false) (fun n => Nat.beq n m) b) a

theorem leb_iff (a b : Int) : leb a b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp [leb, Nat.ble_eq] <;> omega
theorem eqb_iff (a b : Int) : eqb a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [eqb] <;> omega

noncomputable def pick {α : Type} (b : Bool) (x y : α) : α := @Bool.rec (fun _ => α) y x b
@[simp] theorem pick_true {α : Type} (x y : α) : pick true x y = x := rfl
@[simp] theorem pick_false {α : Type} (x y : α) : pick false x y = y := rfl

noncomputable def V.split {α : Type} (v : V) (bad : α) (int : Int → α) (frac : Int → Nat → α) : α :=
  @V.rec (fun _ => α) bad int frac v

/-- `z / d` in lowest terms. -/
noncomputable def lowest (z : Int) (d : Nat) : V :=
  forceNat (Nat.gcd z.natAbs d) fun g => force (Int.tdiv z (Int.ofNat g)) fun y => forceNat (Nat.div d g) fun e =>
    pick (Nat.beq (Nat.mul e g) d && (eqb (Int.mul y (Int.ofNat g)) z && !Nat.beq d 0))
      (pick (Nat.beq e 1) (.int y) (.frac y e)) .bad

theorem lowest_is {r : Rat} {z : Int} {d : Nat} (h : d ≠ 0 → r = (z : Rat) / (d : Rat)) : Is r (lowest z d) := by
  simp only [lowest, forceNat_eq, force_eq]
  generalize Nat.gcd z.natAbs d = g
  generalize Int.tdiv z (Int.ofNat g) = y
  generalize he : Nat.div d g = e
  cases hc : (Nat.beq (Nat.mul e g) d && (eqb (Int.mul y (Int.ofNat g)) z && !Nat.beq d 0)) with
  | false => trivial
  | true =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', eqb_iff] at hc
    obtain ⟨h1, h2, h3⟩ := hc
    have h1 : e * g = d := Nat.eq_of_beq_eq_true h1
    have h3 : d ≠ 0 := fun h => by simp [h] at h3
    have h2 : y * (g : Int) = z := h2
    have hr := h h3
    have e0 : e ≠ 0 := fun h => h3 (by rw [← h1, h, Nat.zero_mul])
    have g0 : g ≠ 0 := fun h => h3 (by rw [← h1, h, Nat.mul_zero])
    have e1 : (e : Rat) ≠ 0 := by exact_mod_cast e0
    have g1 : (g : Rat) ≠ 0 := by exact_mod_cast g0
    have key : r = (y : Rat) / (e : Rat) := by
      rw [hr, ← h2, ← h1, Rat.intCast_mul, Rat.natCast_mul, Rat.intCast_natCast]; grind
    cases hb : Nat.beq e 1 with
    | true =>
      have : e = 1 := Nat.eq_of_beq_eq_true hb
      subst this
      simp only [pick_true, Is, key]; grind
    | false => exact ⟨e0, key⟩

/-- An operation on whole numbers, and on fractions. -/
noncomputable def lift (f : Int → Int → V) (g : Int → Nat → Int → Nat → V) (a b : V) : V :=
  a.split .bad (fun x => b.split .bad (fun y => f x y) fun y e => g x 1 y e)
    fun x d => b.split .bad (fun y => g x d y 1) fun y e => g x d y e

theorem lift_is {op : Rat → Rat → Rat} {f g} (hf : ∀ x y : Int, Is (op x y) (f x y))
    (hg : ∀ (x : Int) (d : Nat) (y : Int) (e : Nat), d ≠ 0 → e ≠ 0 →
      Is (op ((x : Rat) / (d : Rat)) ((y : Rat) / (e : Rat))) (g x d y e))
    {a b : Rat} {u v : V} (ha : Is a u) (hb : Is b v) : Is (op a b) (lift f g u v) := by
  have one : ∀ x : Int, (x : Rat) = (x : Rat) / ((1 : Nat) : Rat) := fun x => by simp [Rat.div_def]; grind
  cases u with
  | bad => trivial
  | int x =>
    cases v with
    | bad => trivial
    | int y => cases ha; cases hb; exact hf x y
    | frac y e => cases ha; obtain ⟨h, rfl⟩ := hb; rw [one x]; exact hg x 1 y e (by decide) h
  | frac x d =>
    obtain ⟨hd, rfl⟩ := ha
    cases v with
    | bad => trivial
    | int y => cases hb; rw [one y]; exact hg x d y 1 hd (by decide)
    | frac y e => obtain ⟨h, rfl⟩ := hb; exact hg x d y e hd h

theorem ne_zero {d : Nat} (h : d ≠ 0) : (d : Rat) ≠ 0 := by exact_mod_cast h

noncomputable def natV (n : Nat) : V := forceNat n fun n => .int (Int.ofNat n)
/-- A shorter way for two natural numbers, which are most numbers here. -/
noncomputable def natural (f : Nat → Nat → V) (g : Int → Int → V) (x y : Int) : V :=
  @Int.rec (fun _ => V) (fun m => @Int.rec (fun _ => V) (fun n => f m n) (fun _ => g x y) y) (fun _ => g x y) x
theorem natural_is {op : Rat → Rat → Rat} {f g} (hf : ∀ m n : Nat, Is (op (m : Int) (n : Int)) (f m n))
    (hg : ∀ x y : Int, Is (op x y) (g x y)) (x y : Int) : Is (op x y) (natural f g x y) := by
  cases x with
  | ofNat m => cases y with
    | ofNat n => exact hf m n
    | negSucc n => exact hg _ _
  | negSucc m => exact hg _ _

noncomputable def add : V → V → V :=
  lift (natural (fun m n => natV (Nat.add m n)) fun x y => force (Int.add x y) .int) fun x d y e =>
    lowest (Int.add (Int.mul x (Int.ofNat e)) (Int.mul y (Int.ofNat d))) (Nat.mul d e)
noncomputable def sub : V → V → V :=
  lift (natural (fun m n => pick (Nat.ble n m) (natV (Nat.sub m n)) (forceNat (Nat.sub n (Nat.succ m)) fun k => .int (.negSucc k)))
    fun x y => force (Int.sub x y) .int) fun x d y e =>
    lowest (Int.sub (Int.mul x (Int.ofNat e)) (Int.mul y (Int.ofNat d))) (Nat.mul d e)
noncomputable def mul : V → V → V :=
  lift (natural (fun m n => natV (Nat.mul m n)) fun x y => force (Int.mul x y) .int) fun x d y e =>
    lowest (Int.mul x y) (Nat.mul d e)
/-- `x / y` for whole numbers. -/
noncomputable def quot (x y : Int) : V :=
  @Int.rec (fun _ => V) (fun n => lowest x n) (fun n => lowest (Int.neg x) (Nat.succ n)) y
noncomputable def div : V → V → V :=
  lift quot fun x d y e => quot (Int.mul x (Int.ofNat e)) (Int.mul y (Int.ofNat d))
noncomputable def neg (a : V) : V :=
  a.split .bad (fun x => force (Int.neg x) .int) fun x d => force (Int.neg x) fun x => .frac x d

theorem add_is {a b : Rat} {u v : V} : Is a u → Is b v → Is (a + b) (add u v) :=
  lift_is (natural_is (fun m n => by simp only [natV, forceNat_eq]; exact (Rat.intCast_add m n).symm)
    fun x y => by simp only [force_eq]; exact (Rat.intCast_add x y).symm) fun x d y e hd he =>
    lowest_is fun _ => by
      have := ne_zero hd; have := ne_zero he
      show _ = ((x * (e : Int) + y * (d : Int) : Int) : Rat) / ((d * e : Nat) : Rat)
      simp only [Rat.intCast_add, Rat.intCast_mul, Rat.natCast_mul, Rat.intCast_natCast]; grind
theorem sub_is {a b : Rat} {u v : V} : Is a u → Is b v → Is (a - b) (sub u v) :=
  lift_is (natural_is (fun m n => by
      simp only [natV, forceNat_eq]
      cases h : Nat.ble n m with
      | true =>
        have : n ≤ m := Nat.ble_eq.mp h
        have e : ((m - n : Nat) : Int) = (m : Int) - (n : Int) := Int.ofNat_sub this
        show ((m : Int) : Rat) - ((n : Int) : Rat) = (((m - n : Nat) : Int) : Rat)
        rw [e, Rat.intCast_sub]
      | false =>
        have : ¬n ≤ m := fun x => by rw [Nat.ble_eq.mpr x] at h; cases h
        have e : Int.negSucc (n - m.succ) = (m : Int) - (n : Int) := by rw [Int.negSucc_eq]; omega
        show ((m : Int) : Rat) - ((n : Int) : Rat) = ((Int.negSucc (n - m.succ) : Int) : Rat)
        rw [e, Rat.intCast_sub])
    fun x y => by simp only [force_eq]; exact (Rat.intCast_sub x y).symm) fun x d y e hd he =>
    lowest_is fun _ => by
      have := ne_zero hd; have := ne_zero he
      show _ = ((x * (e : Int) - y * (d : Int) : Int) : Rat) / ((d * e : Nat) : Rat)
      simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.natCast_mul, Rat.intCast_natCast]; grind
theorem mul_is {a b : Rat} {u v : V} : Is a u → Is b v → Is (a * b) (mul u v) :=
  lift_is (natural_is (fun m n => by simp only [natV, forceNat_eq]; exact (Rat.intCast_mul m n).symm)
    fun x y => by simp only [force_eq]; exact (Rat.intCast_mul x y).symm) fun x d y e hd he =>
    lowest_is fun _ => by
      have := ne_zero hd; have := ne_zero he
      show _ = ((x * y : Int) : Rat) / ((d * e : Nat) : Rat)
      simp only [Rat.intCast_mul, Rat.natCast_mul]; grind
theorem quot_is (x y : Int) : Is ((x : Rat) / (y : Rat)) (quot x y) := by
  cases y with
  | ofNat n => exact lowest_is fun _ => rfl
  | negSucc n =>
    refine lowest_is fun _ => ?_
    have : ((n.succ : Nat) : Rat) ≠ 0 := ne_zero (Nat.succ_ne_zero n)
    show _ = ((-x : Int) : Rat) / _
    rw [Int.negSucc_eq, Rat.intCast_neg, Rat.intCast_neg]
    have : (((n : Int) + 1 : Int) : Rat) = ((n.succ : Nat) : Rat) := rfl
    rw [this]; grind
theorem div_is {a b : Rat} {u v : V} : Is a u → Is b v → Is (a / b) (div u v) :=
  lift_is quot_is fun x d y e hd he => by
    have := ne_zero hd; have := ne_zero he
    have : (x : Rat) / (d : Rat) / ((y : Rat) / (e : Rat)) =
        ((x * (e : Int) : Int) : Rat) / ((y * (d : Int) : Int) : Rat) := by
      simp only [Rat.intCast_mul, Rat.intCast_natCast]
      by_cases hy : (y : Rat) = 0
      · simp [hy, Rat.div_def]
      · grind
    rw [this]; exact quot_is _ _
theorem neg_is {a : Rat} {u : V} (h : Is a u) : Is (-a) (neg u) := by
  cases u with
  | bad => trivial
  | int x => cases h; simp only [neg, V.split, force_eq]; exact (Rat.intCast_neg x).symm
  | frac x d =>
    obtain ⟨hd, rfl⟩ := h
    simp only [neg, V.split, force_eq]
    refine ⟨hd, ?_⟩
    show _ = ((-x : Int) : Rat) / _
    rw [Rat.intCast_neg]; grind

/-- Whether a condition holds, if that can be worked out. -/
inductive T where | bad | yes | no
def Says (p : Prop) : T → Prop
  | .bad => True
  | .yes => p
  | .no => ¬p

noncomputable def T.split {α : Type} (t : T) (bad yes no : α) : α := @T.rec (fun _ => α) bad yes no t
noncomputable def T.of (b : Bool) : T := pick b .yes .no
theorem T.of_says {p : Prop} {b : Bool} (h : b = true ↔ p) : Says p (T.of b) := by
  cases b with
  | true => exact h.mp rfl
  | false => exact fun hp => absurd (h.mpr hp) (by decide)

noncomputable def test (f : Int → Int → Bool) (a b : V) : T :=
  a.split .bad (fun x => b.split .bad (fun y => T.of (f x y)) fun y e => T.of (f (Int.mul x (Int.ofNat e)) y))
    fun x d => b.split .bad (fun y => T.of (f x (Int.mul y (Int.ofNat d)))) fun y e =>
      T.of (f (Int.mul x (Int.ofNat e)) (Int.mul y (Int.ofNat d)))

theorem test_says {p : Rat → Rat → Prop} {f : Int → Int → Bool} (hf : ∀ x y : Int, f x y = true ↔ p x y)
    (hp : ∀ a b c : Rat, 0 < c → (p (a * c) (b * c) ↔ p a b)) {a b : Rat} {u v : V} (ha : Is a u) (hb : Is b v) :
    Says (p a b) (test f u v) := by
  have pos : ∀ {d : Nat}, d ≠ 0 → (0 : Rat) < d := fun h => by exact_mod_cast Nat.pos_of_ne_zero h
  cases u with
  | bad => trivial
  | int x =>
    cases v with
    | bad => trivial
    | int y => cases ha; cases hb; exact T.of_says (hf x y)
    | frac y e =>
      cases ha; obtain ⟨he, rfl⟩ := hb
      refine T.of_says ((hf _ _).trans ?_)
      rw [← hp x _ e (pos he)]
      have := ne_zero he
      have : (y : Rat) / (e : Rat) * (e : Rat) = y := by grind
      rw [this]; show p ((x * (e : Int) : Int) : Rat) _ ↔ _
      rw [Rat.intCast_mul, Rat.intCast_natCast]
  | frac x d =>
    obtain ⟨hd, rfl⟩ := ha
    have h0 := ne_zero hd
    have cx : (x : Rat) / (d : Rat) * (d : Rat) = x := by grind
    cases v with
    | bad => trivial
    | int y =>
      cases hb
      refine T.of_says ((hf _ _).trans ?_)
      rw [← hp _ y d (pos hd), cx]; show p _ ((y * (d : Int) : Int) : Rat) ↔ _
      rw [Rat.intCast_mul, Rat.intCast_natCast]
    | frac y e =>
      obtain ⟨he, rfl⟩ := hb
      have h1 := ne_zero he
      refine T.of_says ((hf _ _).trans ?_)
      rw [← hp (x / d) (y / e) (d * e) (Rat.mul_pos (pos hd) (pos he))]
      have e1 : (x : Rat) / (d : Rat) * ((d : Rat) * (e : Rat)) = x * e := by grind
      have e2 : (y : Rat) / (e : Rat) * ((d : Rat) * (e : Rat)) = y * d := by grind
      rw [e1, e2]; show p ((x * (e : Int) : Int) : Rat) ((y * (d : Int) : Int) : Rat) ↔ _
      simp only [Rat.intCast_mul, Rat.intCast_natCast]

theorem scale_le (a b c : Rat) (h : 0 < c) : a * c ≤ b * c ↔ a ≤ b :=
  ⟨fun e => Rat.le_of_mul_le_mul_right e h, fun e => Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt h)⟩
theorem scale_eq (a b c : Rat) (h : 0 < c) : a * c = b * c ↔ a = b := by
  have : c ≠ 0 := fun e => by rw [e] at h; exact absurd h (by decide)
  constructor
  · intro e; grind
  · intro e; rw [e]

noncomputable def and (a b : T) : T := a.split .bad b .no
noncomputable def or (a b : T) : T := a.split .bad .yes b
noncomputable def not (a : T) : T := a.split .bad .no .yes
noncomputable def le : V → V → T := test leb
noncomputable def eq : V → V → T := test eqb

theorem and_says {p q : Prop} {a b : T} (ha : Says p a) (hb : Says q b) : Says (p ∧ q) (and a b) := by
  cases a with
  | bad => trivial
  | no => exact fun h => ha h.1
  | yes => cases b with
    | bad => trivial
    | yes => exact ⟨ha, hb⟩
    | no => exact fun h => hb h.2
theorem or_says {p q : Prop} {a b : T} (ha : Says p a) (hb : Says q b) : Says (p ∨ q) (or a b) := by
  cases a with
  | bad => trivial
  | yes => exact .inl ha
  | no => cases b with
    | bad => trivial
    | yes => exact .inr hb
    | no => exact fun h => h.elim ha hb
theorem not_says {p : Prop} {a : T} (h : Says p a) : Says (¬p) (not a) := by
  cases a with
  | bad => trivial
  | yes => exact fun n => n h
  | no => exact h
theorem le_says {a b : Rat} {u v : V} : Is a u → Is b v → Says (a ≤ b) (le u v) :=
  test_says (fun x y => (leb_iff x y).trans Rat.intCast_le_intCast.symm) scale_le
theorem eq_says {a b : Rat} {u v : V} : Is a u → Is b v → Says (a = b) (eq u v) :=
  test_says (fun x y => (eqb_iff x y).trans Rat.intCast_inj.symm) scale_eq
theorem ne_says {a b : Rat} {u v : V} (ha : Is a u) (hb : Is b v) : Says (a ≠ b) (not (eq u v)) :=
  not_says (eq_says ha hb)
theorem lt_says {a b : Rat} {u v : V} (ha : Is a u) (hb : Is b v) : Says (a < b) (not (le v u)) := by
  have := not_says (le_says hb ha)
  rwa [Rat.not_le] at this

/-- The first value if the condition holds, else the second. -/
noncomputable def iff (c : T) (a b : V) : V := c.split .bad a b
theorem iff_is {p : Prop} [Decidable p] {c : T} {a b : Rat} {u v : V} (hc : Says p c) (ha : Is a u) (hb : Is b v) :
    Is (if p then a else b) (iff c u v) := by
  cases c with
  | bad => trivial
  | yes => rw [ite_eq_left (show p from hc)]; exact ha
  | no => rw [ite_eq_right (show ¬p from hc)]; exact hb

/-- Go on with a whole number. -/
noncomputable def V.whole {α : Type} (v : V) (bad : α) (f : Int → α) : α := v.split bad f fun _ _ => bad

noncomputable def whole1 (f : Int → V) (a : V) : V := a.whole .bad f
noncomputable def whole2 (f : Int → Int → V) (a b : V) : V := a.whole .bad fun x => b.whole .bad fun y => f x y
theorem whole1_is {op : Rat → Rat} {f} (hf : ∀ x : Int, Is (op x) (f x)) {a : Rat} {u : V} (ha : Is a u) :
    Is (op a) (whole1 f u) := by
  cases u with
  | int x => cases ha; exact hf x
  | _ => trivial
theorem whole2_is {op : Rat → Rat → Rat} {f} (hf : ∀ x y : Int, Is (op x y) (f x y)) {a b : Rat} {u v : V}
    (ha : Is a u) (hb : Is b v) : Is (op a b) (whole2 f u v) := by
  cases u with
  | int x => cases v with
    | int y => cases ha; cases hb; exact hf x y
    | _ => trivial
  | _ => trivial

noncomputable def vmin (a b : V) : V := (le a b).split .bad a b
noncomputable def vmax (a b : V) : V := (le a b).split .bad b a
noncomputable def vabs (a : V) : V := (le (.int 0) a).split .bad a (neg a)
noncomputable def vrem : V → V → V := whole2 (natural (fun m n => pick (Nat.beq n 0) .bad (natV (Nat.mod m n)))
  fun x y => pick (leb y 0) .bad (force (Int.emod x y) .int))
noncomputable def vgcd : V → V → V := whole2 fun x y => natV (Nat.gcd (Int.natAbs x) (Int.natAbs y))
noncomputable def vlcm : V → V → V := whole2 fun x y =>
  natV (Nat.lcm (Int.natAbs x) (Int.natAbs y))
noncomputable def vfloor (a : V) : V := a.split .bad .int fun z d => force (Int.ediv z (Int.ofNat d)) .int
noncomputable def vceil (a : V) : V := neg (vfloor (neg a))
noncomputable def nat1 (f : Nat → V) : Int → V := fun z => @Int.rec (fun _ => V) f (fun _ => .bad) z
noncomputable def vfactorial : V → V := whole1 (nat1 fun n => natV (times1 n))
/-- One row of Pascal's triangle after the other. -/
noncomputable def pascal (n : Nat) : Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun k => @Nat.rec (fun _ => Nat) 1 (fun _ _ => 0) k)
    (fun _ row k => @Nat.rec (fun _ => Nat) 1 (fun j _ => Nat.add (row j) (row (Nat.succ j))) k) n
noncomputable def vchoose : V → V → V := whole2 fun n k =>
  nat1 (fun n => @Int.rec (fun _ => V) (fun k => natV (pascal n k)) (fun _ => .int 0) k) n
/-- A whole number to a power. -/
noncomputable def raise (x : Int) (n : Nat) : Int :=
  @Int.rec (fun _ => Int) (fun x => Int.ofNat (Nat.pow x n))
    (fun x => pick (Nat.beq (Nat.mod n 2) 0) (Int.ofNat (Nat.pow (Nat.succ x) n))
      (Int.neg (Int.ofNat (Nat.pow (Nat.succ x) n)))) x
noncomputable def powNat (a : V) (n : Nat) : V :=
  a.split .bad (fun x => force (raise x n) .int) fun x d => force (raise x n) fun y => forceNat (Nat.pow d n) fun e => .frac y e
noncomputable def vpower (a n : V) : V := n.whole .bad fun n =>
  @Int.rec (fun _ => V) (fun n => powNat a n) (fun n => div (.int 1) (powNat a (Nat.succ n))) n

theorem min_is {a b : Rat} {u v : V} (ha : Is a u) (hb : Is b v) : Is (min a b) (vmin u v) := by
  have h := le_says ha hb
  show Is (if a ≤ b then a else b) _
  simp only [vmin]
  cases hc : le u v with
  | bad => trivial
  | yes => rw [hc] at h; rw [ite_eq_left (show a ≤ b from h)]; exact ha
  | no => rw [hc] at h; rw [ite_eq_right (show ¬a ≤ b from h)]; exact hb
theorem max_is {a b : Rat} {u v : V} (ha : Is a u) (hb : Is b v) : Is (max a b) (vmax u v) := by
  have h := le_says ha hb
  show Is (if a ≤ b then b else a) _
  simp only [vmax]
  cases hc : le u v with
  | bad => trivial
  | yes => rw [hc] at h; rw [ite_eq_left (show a ≤ b from h)]; exact hb
  | no => rw [hc] at h; rw [ite_eq_right (show ¬a ≤ b from h)]; exact ha
theorem abs_is {a : Rat} {u : V} (ha : Is a u) : Is (abs a) (vabs u) := by
  have h := le_says (show Is 0 (.int 0) from rfl) ha
  simp only [vabs, abs]
  cases hc : le (.int 0) u with
  | bad => trivial
  | yes => rw [hc] at h; rw [ite_eq_right (Rat.not_lt.mpr h)]; exact ha
  | no => rw [hc] at h; rw [ite_eq_left (Rat.not_le.mp h)]; exact neg_is ha
theorem rem_is {a b : Rat} {u v : V} : Is a u → Is b v → Is (rem a b) (vrem u v) :=
  whole2_is (natural_is (fun m n => by
      cases h : Nat.beq n 0 with
      | true => trivial
      | false => simp only [pick_false, natV, forceNat_eq, rem, Rat.floor_intCast]; rfl) fun x y => by
    cases h : leb y 0 with
    | true => trivial
    | false => simp only [pick_false, force_eq, rem, Rat.floor_intCast]; rfl)
theorem gcd_is {a b : Rat} {u v : V} : Is a u → Is b v → Is (gcd a b) (vgcd u v) :=
  whole2_is fun x y => by simp only [natV, forceNat_eq, gcd, Rat.floor_intCast]; rfl
theorem lcm_is {a b : Rat} {u v : V} : Is a u → Is b v → Is (lcm a b) (vlcm u v) :=
  whole2_is fun x y => by simp only [natV, forceNat_eq, lcm, Rat.floor_intCast]; rfl
theorem floor_is {a : Rat} {u : V} (h : Is a u) : Is (floor a) (vfloor u) := by
  cases u with
  | bad => trivial
  | int x => cases h; simp only [floor, Rat.floor_intCast]; rfl
  | frac x d =>
    obtain ⟨hd, rfl⟩ := h
    simp only [vfloor, V.split, force_eq]
    show ((((x : Rat) / (d : Rat)).floor : Int) : Rat) = ((x / (d : Int) : Int) : Rat)
    congr 1
    have pos : (0 : Rat) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    have pd : (0 : Int) < d := by omega
    have cancel : (x : Rat) / (d : Rat) * (d : Rat) = x := by have := ne_zero hd; grind
    have below : ∀ z : Int, z ≤ ((x : Rat) / (d : Rat)).floor ↔ z ≤ x / (d : Int) := fun z => by
      rw [Rat.le_floor_iff, ← scale_le _ _ _ pos, cancel, Int.le_ediv_iff_mul_le pd, ← Rat.intCast_le_intCast,
        Rat.intCast_mul, Rat.intCast_natCast]
    exact Int.le_antisymm ((below _).mp (Int.le_refl _)) ((below _).mpr (Int.le_refl _))
theorem ceil_is {a : Rat} {u : V} (h : Is a u) : Is (ceil a) (vceil u) := neg_is (floor_is (neg_is h))
theorem factorial_is {a : Rat} {u : V} : Is a u → Is (factorial a) (vfactorial u) :=
  whole1_is fun x => by
    cases x with
    | ofNat n =>
      simp only [natV, forceNat_eq, factorial, Rat.floor_intCast]; rfl
    | negSucc n => trivial
theorem pascal_eq : ∀ n k, pascal n k = ways n k
  | 0, 0 => by rw [ways]; rfl
  | 0, k + 1 => by rw [ways]; rfl
  | n + 1, 0 => by rw [ways]; rfl
  | n + 1, k + 1 => by rw [ways, ← pascal_eq n k, ← pascal_eq n (k + 1)]; rfl
theorem choose_is {a b : Rat} {u v : V} : Is a u → Is b v → Is (choose a b) (vchoose u v) :=
  whole2_is fun n k => by
    cases n with
    | negSucc n => trivial
    | ofNat n =>
      cases k with
      | ofNat k =>
        have : ¬((Int.ofNat k : Int) : Rat) < 0 := by
          rw [Rat.not_lt]; exact Rat.natCast_nonneg
        simp only [choose, ite_eq_right this, natV, forceNat_eq, Rat.floor_intCast, pascal_eq]; rfl
      | negSucc k =>
        have : ((Int.negSucc k : Int) : Rat) < 0 := by exact_mod_cast Int.negSucc_lt_zero k
        simp only [choose, ite_eq_left this]; rfl
theorem raise_eq (x : Int) (n : Nat) : raise x n = x ^ n := by
  cases x with
  | ofNat x => exact (Int.natCast_pow x n)
  | negSucc x =>
    simp only [raise, Int.negSucc_eq]
    have e : ((Nat.succ x : Nat) : Int) = (x : Int) + 1 := rfl
    have p : Int.ofNat (Nat.pow (Nat.succ x) n) = ((x : Int) + 1) ^ n := by rw [← e]; exact Int.natCast_pow _ n
    cases h : Nat.beq (Nat.mod n 2) 0 with
    | true =>
      have : n % 2 = 0 := Nat.eq_of_beq_eq_true h
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      rw [pick_true, p, Int.pow_mul, Int.pow_mul]; congr 1
    | false =>
      have : n % 2 = 1 := by have := Nat.ne_of_beq_eq_false h; have : n % 2 ≠ 0 := this; omega
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      rw [pick_false, p, Int.pow_succ, Int.pow_succ, Int.pow_mul, Int.pow_mul]
      have : (-((x : Int) + 1)) ^ 2 = ((x : Int) + 1) ^ 2 := by grind
      rw [this]; show -(_ * _) = _; grind
theorem powNat_is {a : Rat} {u : V} (h : Is a u) (n : Nat) : Is (a ^ n) (powNat u n) := by
  cases u with
  | bad => trivial
  | int x => cases h; simp only [powNat, V.split, force_eq, raise_eq]; exact (Rat.intCast_pow x n).symm
  | frac x d =>
    obtain ⟨hd, rfl⟩ := h
    simp only [powNat, V.split, force_eq, forceNat_eq, raise_eq]
    refine ⟨Nat.ne_of_gt (Nat.pow_pos (Nat.pos_of_ne_zero hd)), ?_⟩
    show _ = ((x ^ n : Int) : Rat) / ((d ^ n : Nat) : Rat)
    rw [Rat.intCast_pow, Rat.natCast_pow]
    have h := ne_zero hd
    have h' : ∀ n : Nat, (d : Rat) ^ n ≠ 0 := fun n => by
      have := @Rat.pow_pos (d : Rat) n (by exact_mod_cast Nat.pos_of_ne_zero hd)
      intro e; rw [e] at this; exact absurd this (by decide)
    induction n with
    | zero => rw [Rat.pow_zero, Rat.pow_zero, Rat.pow_zero]; decide +kernel
    | succ n ih => have := h' n; rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]; grind
theorem power_is {a b : Rat} {u v : V} (ha : Is a u) (hb : Is b v) : Is (power a b) (vpower u v) := by
  cases v with
  | int n =>
    cases hb
    cases n with
    | ofNat n =>
      have : (0 : Rat) ≤ ((Int.ofNat n : Int) : Rat) := Rat.natCast_nonneg
      simp only [power, ite_eq_left this, Rat.floor_intCast]; exact powNat_is ha n
    | negSucc n =>
      have : ¬(0 : Rat) ≤ ((Int.negSucc n : Int) : Rat) := by
        rw [Rat.not_le]; exact_mod_cast Int.negSucc_lt_zero n
      simp only [power, ite_eq_right this, ← Rat.intCast_neg, Rat.floor_intCast]
      have e : (a ^ (-Int.negSucc n).toNat)⁻¹ = 1 / a ^ (n + 1) := by rw [Rat.div_def, Rat.one_mul]; rfl
      rw [e]; exact div_is (show Is 1 (.int 1) from rfl) (powNat_is ha _)
  | _ => trivial

/-- Evaluate a value before the next step. -/
noncomputable def V.hold {α : Type} (v : V) (f : V → α) : α :=
  v.split (f .bad) (fun z => f (.int z)) fun z d => f (.frac z d)
theorem V.hold_eq {α : Type} (v : V) (f : V → α) : v.hold f = f v := by cases v <;> rfl

/-- The lowest or the largest value so far. It has no neutral start. -/
inductive Best where | empty | found (v : V)
noncomputable def Best.split {α : Type} (b : Best) (empty : α) (found : V → α) : α :=
  @Best.rec (fun _ => α) empty found b
noncomputable def Best.hold {α : Type} (b : Best) (f : Best → α) : α :=
  b.split (f .empty) fun v => v.hold fun v => f (.found v)
theorem Best.hold_eq {α : Type} (b : Best) (f : Best → α) : b.hold f = f b := by
  cases b with
  | empty => rfl
  | found v => exact V.hold_eq v fun v => f (.found v)

/-- A way to sum up a list of outcomes. `Holds l s` says that the state `s` is
right for the outcomes `l`. Nothing changes a state that is `done`. -/
structure Way (σ : Type) where
  Holds : List Rat → σ → Prop
  bad : σ
  hold : σ → (σ → σ) → σ
  done : σ → Bool
  unknown : ∀ l, Holds l bad
  held : ∀ s f, hold s f = f s
  stays : ∀ l m s, done s = true → Holds l s → Holds (l ++ m) s

noncomputable def V.zero (v : V) : Bool := v.split false (fun z => eqb z 0) fun _ _ => false
theorem V.zero_eq {v : V} (h : v.zero = true) : v = .int 0 := by
  cases v with
  | int z => rw [(eqb_iff z 0).mp h]
  | _ => exact absurd h (by simp [V.zero, V.split])
theorem product_zero (l m : List Rat) (h : product l = 0) : product (l ++ m) = 0 := by
  rw [product, List.foldl_append, show List.foldl (· * ·) 1 l = 0 from h]
  clear h
  induction m with
  | nil => rfl
  | cons a m ih => rw [List.foldl_cons, Rat.zero_mul]; exact ih

noncomputable def adding : Way V where
  Holds l := Is (total l)
  bad := .bad
  hold := V.hold
  done _ := false
  unknown _ := trivial
  held := V.hold_eq
  stays _ _ _ h := by cases h
/-- A product is done at a factor 0. -/
noncomputable def multiplying : Way V where
  Holds l := Is (product l)
  bad := .bad
  hold := V.hold
  done := V.zero
  unknown _ := trivial
  held := V.hold_eq
  stays l m s h hs := by rw [V.zero_eq h] at hs ⊢; exact product_zero l m hs
noncomputable def seeking (best : List Rat → Rat) : Way Best where
  Holds l b := b.split (l = []) fun v => Is (best l) v ∧ (l = [] → v = .bad)
  bad := .found .bad
  hold := Best.hold
  done _ := false
  unknown _ := ⟨trivial, fun _ => rfl⟩
  held := Best.hold_eq
  stays _ _ _ h := by cases h

/-- `f` adds the outcomes `m` to a state. -/
def Step {σ : Type} (w : Way σ) (m : List Rat) (f : σ → σ) : Prop :=
  ∀ l s, w.Holds l s → w.Holds (l ++ m) (f s)

noncomputable def plus (v acc : V) : V := add acc v
noncomputable def times (v acc : V) : V := mul acc v
noncomputable def lower (v : V) (acc : Best) : Best := .found (acc.split v fun u => vmin u v)
noncomputable def higher (v : V) (acc : Best) : Best := .found (acc.split v fun u => vmax u v)

theorem plus_step {a : Rat} {v : V} (h : Is a v) : Step adding [a] (plus v) := fun l s hs => by
  show Is (total (l ++ [a])) _
  rw [total, List.foldl_append]; exact add_is hs h
theorem times_step {a : Rat} {v : V} (h : Is a v) : Step multiplying [a] (times v) := fun l s hs => by
  show Is (product (l ++ [a])) _
  rw [product, List.foldl_append]; exact mul_is hs h
theorem best_step {best : List Rat → Rat} {op : Rat → Rat → Rat} {f : V → V → V} (one : ∀ a, best [a] = a)
    (snoc : ∀ l a, l ≠ [] → best (l ++ [a]) = op (best l) a) (bad : ∀ v, f .bad v = .bad)
    (is : ∀ {a b : Rat} {u v : V}, Is a u → Is b v → Is (op a b) (f u v)) {a : Rat} {v : V} (h : Is a v) :
    Step (seeking best) [a] fun acc => .found (acc.split v fun u => f u v) := fun l s hs => by
  refine ⟨?_, fun e => absurd e (by simp)⟩
  cases s with
  | empty => cases (show l = [] from hs); rw [List.nil_append, one]; exact h
  | found u =>
    cases l with
    | nil => show Is _ (f u v); rw [hs.2 rfl, bad]; trivial
    | cons b l => rw [snoc _ _ (List.cons_ne_nil b l)]; exact is hs.1 h
theorem lower_step {a : Rat} {v : V} (h : Is a v) : Step (seeking least) [a] (lower v) :=
  best_step (fun _ => rfl) (fun l a h => by
    cases l with
    | nil => exact absurd rfl h
    | cons b l => simp only [least, List.cons_append, List.foldl_append, List.foldl_cons, List.foldl_nil])
    (fun _ => rfl) min_is h
theorem higher_step {a : Rat} {v : V} (h : Is a v) : Step (seeking largest) [a] (higher v) :=
  best_step (fun _ => rfl) (fun l a h => by
    cases l with
    | nil => exact absurd rfl h
    | cons b l => simp only [largest, List.cons_append, List.foldl_append, List.foldl_cons, List.foldl_nil])
    (fun _ => rfl) max_is h

theorem total_is {l : List Rat} {f : V → V} (h : Step adding l f) : Is (total l) (f (.int 0)) :=
  h [] (.int 0) (show total [] = ((0 : Int) : Rat) from rfl)
theorem product_is {l : List Rat} {f : V → V} (h : Step multiplying l f) : Is (product l) (f (.int 1)) :=
  h [] (.int 1) (show product [] = ((1 : Int) : Rat) from rfl)
noncomputable def Best.value (b : Best) : V := b.split .bad fun v => v
theorem best_is {best : List Rat → Rat} {l : List Rat} {f : Best → Best} (h : Step (seeking best) l f) :
    Is (best l) (f .empty).value := by
  have := h [] .empty rfl
  revert this
  cases f .empty with
  | empty => intro _; trivial
  | found v => exact fun h => h.1

section
variable {σ : Type} (w : Way σ)

noncomputable def ahead {α : Type} (x : Int) (n : Nat) (f : Int → α) : α :=
  @Int.rec (fun _ => α) (fun m => forceNat (Nat.add m n) fun k => f (.ofNat k)) (fun _ => force (Int.add x (.ofNat n)) f) x
theorem ahead_eq {α : Type} (x : Int) (n : Nat) (f : Int → α) : ahead x n f = f (Int.add x (.ofNat n)) := by
  cases x with
  | ofNat m => exact forceNat_eq _ fun k => f (.ofNat k)
  | negSucc m => exact force_eq _ f

/-- Go through `2 ^ d` whole numbers from `x` on. Halves keep the kernel from
going deep. -/
noncomputable def halves (f : Int → σ → σ) (d : Nat) : Int → σ → σ :=
  @Nat.rec (fun _ => Int → σ → σ) (fun x s => w.hold s fun s => pick (w.done s) s (f x s))
    (fun d go x s => w.hold (go x s) fun s => pick (w.done s) s (ahead x (Nat.pow 2 d) fun y => go y s)) d
/-- Go through `n` whole numbers from `x` on, if there are less than `2 ^ d`. -/
noncomputable def loop (f : Int → σ → σ) (d : Nat) : Nat → Int → σ → σ :=
  @Nat.rec (fun _ => Nat → Int → σ → σ) (fun n _ s => pick (Nat.beq n 0) s w.bad)
    (fun d go n x s => pick (Nat.ble (Nat.pow 2 d) n)
      (ahead x (Nat.pow 2 d) fun y => forceNat (Nat.sub n (Nat.pow 2 d)) fun n =>
        w.hold (halves w f d x s) fun s => go n y s)
      (go n x s)) d
noncomputable def over (a b : V) (f : Int → σ → σ) (s : σ) : σ :=
  a.whole w.bad fun x => b.whole w.bad fun y => forceNat (Int.toNat (Int.add (Int.sub y x) 1)) fun n =>
    loop w f (Nat.succ (Nat.log2 n)) n x s
/-- Go through given numbers. -/
noncomputable def among (xs : List Int) (f : Int → σ → σ) : σ → σ :=
  @List.rec Int (fun _ => σ → σ) (fun s => s) (fun x _ go s => w.hold s fun s => pick (w.done s) s (go (f x s))) xs
/-- An outcome that counts only under a condition. -/
noncomputable def when (c : T) (f : σ → σ) (s : σ) : σ := c.split w.bad (f s) s

variable {w}

/-- The outcomes of `n` whole numbers from `x` on. -/
def outcomes (F : Rat → List Rat) (n : Nat) (x : Int) : List Rat :=
  ((List.range n).map fun (k : Nat) => (x : Rat) + (k : Rat)).flatMap F
theorem outcomes_add (F : Rat → List Rat) (m n : Nat) (x : Int) :
    outcomes F (m + n) x = outcomes F m x ++ outcomes F n (Int.add x (Int.ofNat m)) := by
  rw [outcomes, List.range_add, List.map_append, List.flatMap_append, List.map_map]
  congr 1; rw [outcomes]; congr 1; refine List.map_congr_left fun k _ => ?_
  show (x : Rat) + ((m + k : Nat) : Rat) = ((x + (m : Int) : Int) : Rat) + (k : Rat)
  rw [Rat.intCast_add, Rat.natCast_add, Rat.intCast_natCast]; grind

theorem halves_step {F : Rat → List Rat} {f : Int → σ → σ} (h : ∀ x : Int, Step w (F x) (f x)) : ∀ d (x : Int),
    Step w (outcomes F (2 ^ d) x) (halves w f d x) := by
  intro d
  induction d with
  | zero =>
    intro x l s hs
    show w.Holds _ (w.hold s _)
    rw [w.held]
    have e : outcomes F (2 ^ 0) x = F x := by
      show ([(x : Rat) + ((0 : Nat) : Rat)]).flatMap F = _
      rw [show (x : Rat) + ((0 : Nat) : Rat) = x from Rat.add_zero _, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [e]
    cases hd : w.done s with
    | true => exact w.stays _ _ _ hd hs
    | false => exact h x l s hs
  | succ d ih =>
    intro x l s hs
    show w.Holds _ (w.hold (halves w f d x s) _)
    rw [w.held, Nat.pow_succ, Nat.mul_two, outcomes_add, ← List.append_assoc]
    have first := ih x l s hs
    cases hd : w.done (halves w f d x s) with
    | true => exact w.stays _ _ _ hd first
    | false => rw [pick_false, ahead_eq]; exact ih _ _ _ first
theorem loop_step {F : Rat → List Rat} {f : Int → σ → σ} (h : ∀ x : Int, Step w (F x) (f x)) : ∀ d n (x : Int),
    Step w (outcomes F n x) (loop w f d n x) := by
  intro d
  induction d with
  | zero =>
    intro n x l s hs
    show w.Holds _ (pick (Nat.beq n 0) s w.bad)
    cases hn : Nat.beq n 0 with
    | true =>
      rw [Nat.eq_of_beq_eq_true hn, show outcomes F 0 x = [] from rfl, List.append_nil]; exact hs
    | false => exact w.unknown _
  | succ d ih =>
    intro n x l s hs
    show w.Holds _ (pick (Nat.ble (2 ^ d) n) _ _)
    cases hn : Nat.ble (2 ^ d) n with
    | true =>
      have e : 2 ^ d + (n - 2 ^ d) = n := Nat.add_sub_cancel' (Nat.ble_eq.mp hn)
      rw [pick_true, ahead_eq, forceNat_eq, w.held, ← e, outcomes_add, ← List.append_assoc, e]
      exact ih _ _ _ _ (halves_step h d x l s hs)
    | false => exact ih n x l s hs
theorem over_step {F : Rat → List Rat} {f : Int → σ → σ} {a b : Rat} {u v : V} (ha : Is a u) (hb : Is b v)
    (h : ∀ x : Int, Step w (F x) (f x)) : Step w ((upto a b).flatMap F) (over w u v f) := by
  cases u with
  | int x => cases v with
    | int y =>
      cases ha; cases hb
      have : (upto x y).flatMap F = outcomes F (y - x + 1).toNat x := by
        rw [upto, ← Rat.intCast_sub]
        have : ((y - x : Int) : Rat) + 1 = ((y - x + 1 : Int) : Rat) := by rw [Rat.intCast_add]; rfl
        rw [this, Rat.floor_intCast, outcomes]
      rw [this]
      intro l s hs
      have e : over w (.int x) (.int y) f s = loop w f _ (y - x + 1).toNat x s :=
        forceNat_eq (y - x + 1).toNat fun n => loop w f (Nat.succ (Nat.log2 n)) n x s
      rw [e]; exact loop_step h _ _ _ l s hs
    | _ => exact fun _ _ _ => w.unknown _
  | _ => exact fun _ _ _ => w.unknown _
theorem among_step {F : Rat → List Rat} {f : Int → σ → σ} (h : ∀ x : Int, Step w (F x) (f x)) (xs : List Int) :
    Step w ((cast xs).flatMap F) (among w xs f) := by
  induction xs with
  | nil => intro l s hs; rw [show (cast []).flatMap F = [] from rfl, List.append_nil]; exact hs
  | cons x xs ih =>
    intro l s hs
    show w.Holds _ (w.hold s _)
    rw [w.held]
    cases hd : w.done s with
    | true => exact w.stays _ _ _ hd hs
    | false =>
      rw [show (cast (x :: xs)).flatMap F = F x ++ (cast xs).flatMap F from rfl, ← List.append_assoc]
      exact ih _ _ (h x l s hs)
theorem when_step {p : Prop} [Decidable p] {c : T} {m : List Rat} {f : σ → σ} (hc : Says p c) (h : Step w m f) :
    Step w (if p then m else []) (when w c f) := fun l s hs => by
  cases c with
  | bad => exact w.unknown _
  | yes => rw [ite_eq_left (show p from hc)]; exact h l s hs
  | no => rw [ite_eq_right (show ¬p from hc), List.append_nil]; exact hs
end

/-- The entry in row `i` and column `j` of a matrix, both counted from one. -/
def cell (m : List (List V)) (i j : Rat) : Rat :=
  (((m[i.floor.toNat - 1]?.getD [])[j.floor.toNat - 1]?).getD .bad).number
noncomputable def vcell (m : List (List V)) : V → V → V := whole2 fun i j =>
  ((((m[i.toNat - 1]?.getD [])[j.toNat - 1]?).getD .bad)).split .bad .int fun z d => pick (Nat.beq d 0) .bad (.frac z d)
theorem cell_is {m : List (List V)} {a b : Rat} {u v : V} : Is a u → Is b v → Is (cell m a b) (vcell m u v) :=
  whole2_is fun i j => by
    simp only [cell, Rat.floor_intCast]
    cases ((m[i.toNat - 1]?.getD [])[j.toNat - 1]?).getD .bad with
    | bad => trivial
    | int z => rfl
    | frac z d =>
      cases h : Nat.beq d 0 with
      | true => simp only [V.split, h]; trivial
      | false => simp only [V.split, h]; exact ⟨Nat.ne_of_beq_eq_false h, rfl⟩

/-- Look up an entry whose indices are worked out first. -/
noncomputable def entry (f : List Int → V) (vs : List V) : V :=
  @List.rec V (fun _ => (List Int → V) → V) (fun f => f [])
    (fun v _ go f => v.whole .bad fun z => go fun zs => f (z :: zs)) vs f
inductive Each : List Rat → List V → Prop where
  | nil : Each [] []
  | cons {a u l m} : Is a u → Each l m → Each (a :: l) (u :: m)
theorem entry_is {F : List Rat → Rat} {f : List Int → V} (h : ∀ key, Is (F (cast key)) (f key)) {l : List Rat}
    {m : List V} (e : Each l m) : Is (F l) (entry f m) := by
  induction e generalizing F f with
  | nil => exact h []
  | @cons a u l m ha _ ih =>
    cases u with
    | int z => cases ha; exact ih (F := fun l => F ((z : Rat) :: l)) fun key => h (z :: key)
    | _ => trivial

theorem num_is {a : Rat} {z : Int} (h : a = z) : Is a (.int z) := h
theorem frac_is {a b : Rat} {z : Int} {d : Nat} (ha : a = z) (hb : b = d) (h : Nat.beq d 0 = false) :
    Is (a / b) (.frac z d) := ⟨Nat.ne_of_beq_eq_false h, by rw [ha, hb]⟩

/-- The entries that are known, each with its level. -/
inductive Tree where
  | none
  | entry (level : Nat) (v : V)
  | node (l : Tree) (k : Int) (here r : Tree)

/-- The leaf of a key. The kernel remembers it for the next time. -/
noncomputable def Tree.seek (t : Tree) : List Int → Tree :=
  @Tree.rec (fun _ => List Int → Tree) (fun _ => .none)
    (fun m v key => @List.rec Int (fun _ => Tree) (.entry m v) (fun _ _ _ => .none) key)
    (fun _ k _ _ left here right key => @List.rec Int (fun _ => Tree) .none
      (fun i rest _ => pick (eqb i k) (here rest) (pick (leb i k) (left key) (right key))) key) t
/-- The value of a leaf whose level is below `n`. -/
noncomputable def Tree.under (n : Nat) (t : Tree) : V :=
  @Tree.rec (fun _ => V) .bad (fun m v => pick (Nat.ble (Nat.succ m) n) v .bad) (fun _ _ _ _ _ _ _ => .bad) t
noncomputable def Tree.find (n : Nat) (t : Tree) (key : List Int) : V := (t.seek key).under n

/-- Is the entry known? -/
def Tree.has : Tree → List Int → Bool
  | .none, _ => false
  | .entry _ _, key => key.isEmpty
  | .node _ _ _ _, [] => false
  | .node l k here r, i :: key => if i = k then here.has key else if i ≤ k then l.has (i :: key) else r.has (i :: key)

/-- Check every entry of the tree. The key so far is reversed. -/
noncomputable def Tree.all (p : List Int → Nat → V → Bool) (t : Tree) : List Int → Bool :=
  @Tree.rec (fun _ => List Int → Bool) (fun _ => true) (fun m v key => p key.reverse m v)
    (fun _ k _ _ left here right key => left key && (here (k :: key) && right key)) t

theorem Tree.seek_node (l : Tree) (k : Int) (here r : Tree) (i : Int) (key : List Int) :
    (Tree.node l k here r).seek (i :: key) =
      if i = k then here.seek key else if i ≤ k then l.seek (i :: key) else r.seek (i :: key) := by
  show pick (eqb i k) (here.seek key) (pick (leb i k) (l.seek (i :: key)) (r.seek (i :: key))) = _
  have e := eqb_iff i k
  have le := leb_iff i k
  cases h : eqb i k with
  | true => rw [ite_eq_left (e.mp h)]; rfl
  | false =>
    rw [ite_eq_right (fun x => by rw [e.mpr x] at h; cases h)]
    cases h : leb i k with
    | true => rw [ite_eq_left (le.mp h)]; rfl
    | false => rw [ite_eq_right (fun x => by rw [le.mpr x] at h; cases h)]; rfl

theorem Tree.all_has {p : List Int → Nat → V → Bool} {t : Tree} : ∀ {pre : List Int}, t.all p pre = true →
    ∀ key, t.has key = true → ∃ m v, p (pre.reverse ++ key) m v = true ∧ t.seek key = .entry m v := by
  induction t with
  | none => intro pre _ key h; simp [Tree.has] at h
  | entry m v =>
    intro pre h key hk
    simp only [Tree.has, List.isEmpty_iff] at hk; subst hk
    exact ⟨m, v, by rw [List.append_nil]; exact h, rfl⟩
  | node l k here r il ih ir =>
    intro pre h key hk
    simp only [Tree.all, Bool.and_eq_true] at h
    cases key with
    | nil => simp [Tree.has] at hk
    | cons i key =>
      simp only [Tree.has] at hk
      rw [Tree.seek_node]
      by_cases e : i = k
      · subst e
        rw [ite_eq_left rfl] at hk ⊢
        obtain ⟨m, v, hp, hf⟩ := ih h.2.1 key hk
        exact ⟨m, v, by rw [List.reverse_cons, List.append_assoc] at hp; exact hp, hf⟩
      · rw [ite_eq_right e] at hk ⊢
        by_cases le : i ≤ k
        · rw [ite_eq_left le] at hk ⊢; exact il h.1 _ hk
        · rw [ite_eq_right le] at hk ⊢; exact ir h.2.2 _ hk

theorem Tree.find_none {t : Tree} : ∀ {key : List Int}, t.has key = false → ∀ n, t.find n key = .bad := by
  suffices h : ∀ {key : List Int}, t.has key = false → t.seek key = .none from
    fun {key} hk n => by show (t.seek key).under n = _; rw [h hk]; rfl
  induction t with
  | none => intro key _; rfl
  | entry m v =>
    intro key h
    cases key with
    | nil => simp [Tree.has] at h
    | cons => rfl
  | node l k here r il ih ir =>
    intro key h
    cases key with
    | nil => rfl
    | cons i key =>
      simp only [Tree.has] at h
      rw [Tree.seek_node]
      by_cases e : i = k
      · rw [ite_eq_left e] at h ⊢; exact ih h
      · rw [ite_eq_right e] at h ⊢
        by_cases le : i ≤ k
        · rw [ite_eq_left le] at h ⊢; exact il h
        · rw [ite_eq_right le] at h ⊢; exact ir h

/-- Two values that were both worked out and agree. -/
noncomputable def same (a b : V) : Bool :=
  a.split false (fun x => b.split false (fun y => eqb x y) fun _ _ => false)
    fun x d => b.split false (fun _ => false) fun y e =>
      eqb x y && (Nat.beq d e && !Nat.beq d 0)

theorem same_eq {a b : V} (h : same a b = true) : a = b ∧ a ≠ .bad ∧ Is a.number a := by
  cases a with
  | bad => simp only [same, V.split] at h; cases h
  | int x =>
    cases b with
    | bad | frac _ _ => simp only [same, V.split] at h; cases h
    | int y =>
      simp only [same, V.split, eqb_iff] at h
      subst h
      exact ⟨rfl, V.noConfusion, rfl⟩
  | frac x d =>
    cases b with
    | bad | int _ => simp only [same, V.split] at h; cases h
    | frac y e =>
      simp only [same, V.split, Bool.and_eq_true, Bool.not_eq_true', eqb_iff, Nat.beq_eq] at h
      obtain ⟨rfl, rfl, hd⟩ := h
      exact ⟨rfl, V.noConfusion, Nat.ne_of_beq_eq_false hd, rfl⟩
theorem Is.number {r : Rat} {v : V} (h : Is r v) (hv : v ≠ .bad) : r = v.number := by
  cases v with
  | bad => exact absurd rfl hv
  | int => exact h
  | frac => exact h.2

section
variable {ι : Type} (rule : (ι → List Rat → Rat) → ι → List Rat → Rat)
  (fast : (ι → List Int → V) → ι → List Int → V) (known : ι → Tree)

/-- The table follows the rules at every known entry. -/
def Follows (table : ι → List Rat → Rat) : Prop :=
  ∀ n key, (known n).has key = true → table n (cast key) = rule table n (cast key)

/-- Each known entry comes out again from known entries of a lower level. -/
noncomputable def works (n : ι) : Bool :=
  (known n).all (fun key m v => same (fast (fun n => (known n).find m) n key) v) []

variable {rule fast known}

/-- What is known is right for `table`. -/
def Fits (table : ι → List Rat → Rat) (look : ι → List Int → V) : Prop :=
  ∀ n key, Is (table n (cast key)) (look n key)

theorem follow (sound : ∀ table look, Fits table look → Fits (rule table) (fast look))
    (checked : ∀ n, works fast known n = true) :
    (∃ table, Follows rule known table) ∧
      ∀ table, Follows rule known table → ∀ m, Fits table fun n => (known n).find m := by
  have entry : ∀ n key, (known n).has key = true → ∃ m v, (v ≠ V.bad ∧ Is v.number v) ∧
      fast (fun n => (known n).find m) n key = v ∧ (known n).seek key = .entry m v :=
    fun n key h => by
      obtain ⟨m, v, hp, hf⟩ := Tree.all_has (checked n) key h
      have ⟨e, hb⟩ := same_eq hp
      exact ⟨m, v, e ▸ hb, e, hf⟩
  have value : ∀ {n key m v}, (known n).seek key = .entry m v → ∀ k,
      (known n).find k key = pick (Nat.ble (m + 1) k) v .bad := fun {n key m v} h k => by
    show ((known n).seek key).under k = _
    rw [h]; rfl
  constructor
  · -- The known values themselves follow the rules.
    let table : ι → List Rat → Rat := fun n key =>
      (@Tree.rec (fun _ => V) .bad (fun _ v => v) (fun _ _ _ _ _ _ _ => .bad)
        ((known n).seek (key.map (·.floor)))).number
    have back : ∀ key : List Int, (cast key).map (·.floor) = key := fun key => by
      simp only [cast, List.map_map]
      conv => rhs; rw [← List.map_id key]
      exact List.map_congr_left fun z _ => Rat.floor_intCast z
    have good : ∀ m, Fits table fun n => (known n).find m := fun m n key => by
      cases h : (known n).has key with
      | false => show Is _ ((known n).find _ key); rw [Tree.find_none h]; trivial
      | true =>
        obtain ⟨k, v, hv, _, hs⟩ := entry n key h
        show Is _ ((known n).find _ key)
        rw [value hs, show table n (cast key) = v.number by simp only [table]; rw [back, hs]]
        cases Nat.ble (k + 1) m with
        | false => trivial
        | true => exact hv.2
    refine ⟨table, fun n key h => ?_⟩
    obtain ⟨m, v, hv, e, hs⟩ := entry n key h
    have a := sound table _ (good m) n key
    have b : Is _ ((known n).find _ key) := good (m + 1) n key
    rw [e] at a
    rw [value hs, (by simp : Nat.ble (m + 1) (m + 1) = true), pick_true] at b
    rw [b.number hv.1, a.number hv.1]
  · intro table ht m
    -- By level: what an entry needs is known before it.
    induction m with
    | zero =>
      intro n key
      cases h : (known n).has key with
      | false => show Is _ ((known n).find _ key); rw [Tree.find_none h]; trivial
      | true => obtain ⟨m, v, _, _, hs⟩ := entry n key h; show Is _ ((known n).find _ key); rw [value hs]; trivial
    | succ m ih =>
      intro n key
      cases h : (known n).has key with
      | false => show Is _ ((known n).find _ key); rw [Tree.find_none h]; trivial
      | true =>
        obtain ⟨k, v, _, e, hs⟩ := entry n key h
        show Is _ ((known n).find _ key)
        rw [value hs]
        cases hk : Nat.ble (k + 1) (m + 1) with
        | false => trivial
        | true =>
          have low : Fits table fun n => (known n).find k := fun n key => by
            cases h : (known n).has key with
            | false => show Is _ ((known n).find _ key); rw [Tree.find_none h]; trivial
            | true =>
              obtain ⟨j, u, _, _, hs⟩ := entry n key h
              have low : Is _ ((known n).find _ key) := ih n key
              show Is _ ((known n).find _ key)
              rw [value hs] at low ⊢
              cases hj : Nat.ble (j + 1) k with
              | false => trivial
              | true =>
                have : j + 1 ≤ k := Nat.ble_eq.mp hj
                have : k + 1 ≤ m + 1 := Nat.ble_eq.mp hk
                have hm : Nat.ble (j + 1) m = true := Nat.ble_eq.mpr (by omega)
                rw [hm] at low; exact low
          have := sound table _ low n key
          rw [e] at this; rw [ht n key h]; exact this

/-- The entries that a question uses. -/
def Uses (used : List (ι × List Int × V)) (table : ι → List Rat → Rat) : Prop :=
  ∀ u ∈ used, table u.1 (cast u.2.1) = u.2.2.number

theorem certify_used (sound : ∀ table look, Fits table look → Fits (rule table) (fast look))
    (checked : ∀ n, works fast known n = true) {used : List (ι × List Int × V)} (m : Nat)
    (h : (used.all fun u => same ((known u.1).find m u.2.1) u.2.2) = true) :
    (∃ table, Follows rule known table) ∧ ∀ table, Follows rule known table → Uses used table := by
  have ⟨one, all⟩ := follow sound checked
  refine ⟨one, fun table ht u hu => ?_⟩
  obtain ⟨e, hv, _⟩ := same_eq (List.all_eq_true.mp h u hu)
  have : Is _ ((known u.1).find m u.2.1) := all table ht m u.1 u.2.1
  rw [e] at this hv
  exact this.number hv

theorem certify (sound : ∀ table look, Fits table look → Fits (rule table) (fast look))
    (checked : ∀ n, works fast known n = true) {goal : (ι → List Rat → Rat) → Rat} {quick : (ι → List Int → V) → V}
    (meant : ∀ table look, Fits table look → Is (goal table) (quick look)) (m : Nat) (v : V)
    (h : same (quick fun n => (known n).find m) v = true) :
    (∃ table, Follows rule known table) ∧ ∀ table, Follows rule known table → goal table = v.number := by
  have ⟨one, all⟩ := follow sound checked
  obtain ⟨e, hv, _⟩ := same_eq h
  refine ⟨one, fun table ht => ?_⟩
  have := meant table _ (all table ht m)
  rw [e] at this hv
  exact this.number hv
end

theorem unknown_is {r : Rat} : Is r .bad := trivial
theorem unknown_says {p : Prop} : Says p .bad := trivial
-- Lean would work out long sums where it only has to read a statement.
attribute [irreducible] Is Says

end Nietslov.Rules
