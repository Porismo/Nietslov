/-! Counts of the positive whole solutions of a sum of fractions w/(v*x^k),
one term for each unknown. Some unknown is the smallest, and only finitely
many values are small enough for all terms together to reach the sum. So go
through these values, say how many of the unknowns of each kind have it, and
count the others above it. `count` proves once that this finds each solution
exactly once. Equal unknowns are told apart by a binomial coefficient. -/
namespace Nietslov.Fractions

/-- The term w/(v*x^k). -/
structure Kind where
  w : Nat
  v : Nat
  k : Nat
  deriving DecidableEq
def Kind.term (t : Kind) (x : Nat) : Rat := (t.w : Rat) / ((t.v : Rat) * (x : Rat) ^ t.k)

/-- Unknowns with their terms and least values, and one value for each. -/
def Sol : List (Kind × Nat) → Rat → List Nat → Prop
  | [], q, [] => q = 0
  | (t, low) :: l, q, x :: xs => low ≤ x ∧ Sol l (q - t.term x) xs
  | _, _, _ => False

/-- Exactly `n` things have a property. -/
def Has {α : Type} (P : α → Prop) (n : Nat) : Prop :=
  ∃ l : List α, l.Nodup ∧ (∀ x, x ∈ l ↔ P x) ∧ l.length = n

theorem Has.none {α : Type} {P : α → Prop} (h : ∀ x, ¬P x) : Has P 0 :=
  ⟨[], List.nodup_nil, fun x => by simp [h x], rfl⟩
theorem Has.one {α : Type} {P : α → Prop} (a : α) (h : ∀ x, P x ↔ x = a) : Has P 1 :=
  ⟨[a], by simp, fun x => by simp [h x], rfl⟩
theorem Has.or {α : Type} {P Q R : α → Prop} {m n : Nat} : Has P m → Has Q n →
    (∀ x, P x → ¬Q x) → (∀ x, R x ↔ P x ∨ Q x) → Has R (m + n) := by
  rintro ⟨l, hl, pl, rfl⟩ ⟨r, hr, pr, rfl⟩ apart all
  refine ⟨l ++ r, List.nodup_append.mpr ⟨hl, hr, ?_⟩, fun x => ?_, List.length_append⟩
  · intro a ha b hb e
    subst e
    exact apart a ((pl a).mp ha) ((pr a).mp hb)
  · rw [List.mem_append, pl, pr, all]
theorem Has.map {α β : Type} {P : α → Prop} {Q : β → Prop} {n : Nat} (f : α → β) (g : β → α)
    (to : ∀ x, P x → Q (f x) ∧ g (f x) = x) (back : ∀ y, Q y → P (g y) ∧ f (g y) = y) : Has P n → Has Q n := by
  rintro ⟨l, hl, pl, rfl⟩
  refine ⟨l.map f, ?_, fun y => ?_, List.length_map f⟩
  · refine List.pairwise_map.mpr (hl.imp_of_mem fun {a b} ha hb ne e => ne ?_)
    rw [← (to a ((pl a).mp ha)).2, e, (to b ((pl b).mp hb)).2]
  · rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (to x ((pl x).mp hx)).1
    · exact fun h => ⟨g y, (pl _).mpr (back y h).1, (back y h).2⟩

/-- The number of solutions. -/
def Count (l : List (Kind × Nat)) (q : Rat) : Nat → Prop := Has (Sol l q)

theorem Count.perm {l r : List (Kind × Nat)} (h : l.Perm r) :
    ∃ f g : List Nat → List Nat, (∀ q x, Sol l q x → Sol r q (f x) ∧ g (f x) = x) ∧
      ∀ q x, Sol r q x → Sol l q (g x) ∧ f (g x) = x := by
  induction h with
  | nil => exact ⟨id, id, fun _ _ h => ⟨h, rfl⟩, fun _ _ h => ⟨h, rfl⟩⟩
  | cons t _ ih =>
    obtain ⟨f, g, to, back⟩ := ih
    refine ⟨fun | [] => [] | x :: xs => x :: f xs, fun | [] => [] | x :: xs => x :: g xs, ?_, ?_⟩
    · intro q x h
      cases x with
      | nil => cases h
      | cons x xs => exact ⟨⟨h.1, (to _ _ h.2).1⟩, by simp only [(to _ _ h.2).2]⟩
    · intro q x h
      cases x with
      | nil => cases h
      | cons x xs => exact ⟨⟨h.1, (back _ _ h.2).1⟩, by simp only [(back _ _ h.2).2]⟩
  | swap s t l =>
    have turn : ∀ (s t : Kind × Nat) q x, Sol (s :: t :: l) q x →
        ∃ a b xs, x = a :: b :: xs ∧ Sol (t :: s :: l) q (b :: a :: xs) := by
      intro s t q x h
      match x, h with
      | [], h => cases h
      | [_], h => cases h.2
      | a :: b :: xs, h =>
        refine ⟨a, b, xs, rfl, h.2.1, h.1, ?_⟩
        have e : q - t.1.term b - s.1.term a = q - s.1.term a - t.1.term b := by grind
        rw [e]
        exact h.2.2
    let f : List Nat → List Nat := fun | a :: b :: xs => b :: a :: xs | x => x
    refine ⟨f, f, ?_, ?_⟩ <;>
    · intro q x h
      obtain ⟨a, b, xs, rfl, h'⟩ := turn _ _ q x h
      exact ⟨h', rfl⟩
  | trans _ _ one two =>
    obtain ⟨f, g, to, back⟩ := one
    obtain ⟨f', g', to', back'⟩ := two
    refine ⟨f' ∘ f, g ∘ g', fun q x h => ?_, fun q x h => ?_⟩
    · have a := to q x h
      have b := to' q _ a.1
      exact ⟨b.1, by simp only [Function.comp, b.2, a.2]⟩
    · have a := back' q x h
      have b := back q _ a.1
      exact ⟨b.1, by simp only [Function.comp, b.2, a.2]⟩
theorem Count.order {l r : List (Kind × Nat)} {q : Rat} {n : Nat} (h : l.Perm r) (c : Count l q n) : Count r q n := by
  obtain ⟨f, g, to, back⟩ := Count.perm h
  exact Has.map f g (to q) (back q) c

/-- The first unknown has its least value or a larger one. -/
theorem Count.split {t : Kind} {x : Nat} {l : List (Kind × Nat)} {q : Rat} {m n : Nat}
    (here : Count l (q - t.term x) m) (above : Count ((t, x + 1) :: l) q n) : Count ((t, x) :: l) q (m + n) := by
  have here : Has (fun y : List Nat => ∃ ys, y = x :: ys ∧ Sol l (q - t.term x) ys) m :=
    Has.map (x :: ·) List.tail (fun y h => ⟨⟨y, rfl, h⟩, rfl⟩) (by rintro _ ⟨ys, rfl, h⟩; exact ⟨h, rfl⟩) here
  refine Has.or here above ?_ fun y => ?_
  · rintro _ ⟨ys, rfl, _⟩ h
    exact absurd h.1 (by omega)
  · cases y with
    | nil => simp [Sol]
    | cons y ys =>
      simp only [Sol, List.cons.injEq]
      constructor
      · rintro ⟨h, s⟩
        rcases Nat.lt_or_eq_of_le h with h | h
        · exact .inr ⟨h, s⟩
        · subst h
          exact .inl ⟨ys, ⟨rfl, rfl⟩, s⟩
      · rintro (⟨_, ⟨rfl, rfl⟩, s⟩ | ⟨h, s⟩)
        · exact ⟨Nat.le_refl _, s⟩
        · exact ⟨by omega, s⟩

theorem Count.empty {q : Rat} (h : q = 0) : Count [] q 1 :=
  Has.one [] fun x => by cases x <;> simp [Sol, h]
theorem Count.unfit {q : Rat} (h : q ≠ 0) : Count [] q 0 :=
  Has.none fun x => by cases x <;> simp [Sol, h]

theorem cast_ne {b : Nat} (h : 0 < b) : (b : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr h)
theorem below {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) : (a : Rat) / b < (c : Rat) / d ↔ a * d < c * b := by
  have e : (c : Rat) / d * b = ((c * b : Nat) : Rat) / d := by
    rw [Rat.natCast_mul]; have := cast_ne hd; grind
  rw [Rat.div_lt_iff (Rat.natCast_pos.mpr hb), e, Rat.lt_div_iff (Rat.natCast_pos.mpr hd), ← Rat.natCast_mul,
    Rat.natCast_lt_natCast]
theorem same {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) : (a : Rat) / b = (c : Rat) / d ↔ a * d = c * b := by
  have one := below (a := a) (c := c) hb hd
  have two := below (a := c) (c := a) hd hb
  constructor
  · intro h
    rw [h] at one two
    have := mt one.mpr (Rat.lt_irrefl)
    have := mt two.mpr (Rat.lt_irrefl)
    omega
  · intro h
    have := mt one.mp (by omega)
    have := mt two.mp (by omega)
    exact Rat.le_antisymm (Rat.not_lt.mp ‹¬(c : Rat) / d < _›) (Rat.not_lt.mp ‹¬(a : Rat) / b < _›)

theorem Kind.term_eq (t : Kind) (x : Nat) : t.term x = (t.w : Rat) / ((t.v * x ^ t.k : Nat) : Rat) := by
  rw [Rat.natCast_mul, Rat.natCast_pow]; rfl
def Kind.Fine (t : Kind) : Prop := 0 < t.w ∧ 0 < t.v ∧ 0 < t.k
instance (t : Kind) : Decidable t.Fine := inferInstanceAs (Decidable (_ ∧ _))
theorem Kind.Fine.under {t : Kind} (h : t.Fine) {x : Nat} (hx : 0 < x) : 0 < t.v * x ^ t.k :=
  Nat.mul_pos h.2.1 (Nat.pow_pos hx)
theorem Kind.Fine.pos {t : Kind} (h : t.Fine) {x : Nat} (hx : 0 < x) : 0 < t.term x := by
  have := (below (a := 0) (b := 1) (c := t.w) (by decide) (h.under hx)).mpr (by have := h.1; omega)
  rw [t.term_eq]
  simpa [Rat.div_def] using this
theorem Kind.Fine.falls {t : Kind} (h : t.Fine) {x y : Nat} (hx : 0 < x) (hy : x ≤ y) : t.term y ≤ t.term x := by
  rw [t.term_eq, t.term_eq]
  refine Rat.not_lt.mp fun l => ?_
  have := (below (h.under hx) (h.under (by omega))).mp l
  have := Nat.mul_le_mul_left t.w (Nat.mul_le_mul_left t.v (Nat.pow_le_pow_left hy t.k))
  omega

/-- No terms are larger than those of the least values. -/
def top : List (Kind × Nat) → Rat
  | [] => 0
  | (t, low) :: l => t.term low + top l
def Fits (l : List (Kind × Nat)) : Prop := ∀ u ∈ l, u.1.Fine ∧ 0 < u.2
theorem Sol.le_top : ∀ {l : List (Kind × Nat)} {q : Rat} {x : List Nat}, Fits l → Sol l q x → q ≤ top l
  | [], _, [], _, h => by rw [h]; exact Rat.le_refl
  | (t, low) :: l, q, x :: xs, ok, h => by
    have f := ok (t, low) (.head _)
    have := f.1.falls f.2 h.1
    have := Sol.le_top (fun u hu => ok u (.tail _ hu)) h.2
    show q ≤ t.term low + top l
    grind
theorem Sol.pos : ∀ {l : List (Kind × Nat)} {q : Rat} {x : List Nat}, Fits l → l ≠ [] → Sol l q x → 0 < q
  | (t, low) :: l, q, x :: xs, ok, _, h => by
    have f := ok (t, low) (.head _)
    have := f.1.pos (Nat.lt_of_lt_of_le f.2 h.1)
    cases l with
    | nil => cases xs with
      | nil => have : q - t.term x = 0 := h.2; grind
      | cons => cases h.2
    | cons u l => have := Sol.pos (fun u hu => ok u (.tail _ hu)) (List.cons_ne_nil u l) h.2; grind
theorem Count.beyond {l : List (Kind × Nat)} {q : Rat} (ok : Fits l) (h : top l < q) : Count l q 0 :=
  Has.none fun _ s => absurd (s.le_top ok) (Rat.not_le.mpr h)
theorem Count.positive {l : List (Kind × Nat)} {q : Rat} (ok : Fits l) (ne : l ≠ []) (h : q ≤ 0) : Count l q 0 :=
  Has.none fun _ s => absurd (s.pos ok ne) (Rat.not_lt.mpr h)

/-- The ways to pick `k` of `n` things. -/
def ways : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => ways n k + ways n (k + 1)
theorem ways_above : ∀ {n k : Nat}, n < k → ways n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by simp only [ways, ways_above (show n < k by omega), ways_above (show n < k + 1 by omega)]
theorem ways_zero (n : Nat) : ways n 0 = 1 := by cases n <;> rfl

/-- Decide `m` equal unknowns one after the other. -/
def pile : Nat → (Nat → Nat) → Nat
  | 0, c => c 0
  | m + 1, c => pile m (fun i => c (i + 1)) + pile m c
/-- Say at once how many of them have the value. -/
def front (m : Nat) (c : Nat → Nat) : Nat → Nat → Nat
  | 0, j => ways m j * c j
  | r + 1, j => ways m j * c j + front m c r (j + 1)
theorem front_shift (m : Nat) (c : Nat → Nat) : ∀ r j,
    front (m + 1) c r (j + 1) = front m (fun i => c (i + 1)) r j + front m c r (j + 1)
  | 0, j => by simp only [front, ways, Nat.add_mul]
  | r + 1, j => by simp only [front, front_shift m c r (j + 1), ways, Nat.add_mul]; omega
theorem front_last (m : Nat) (c : Nat → Nat) : ∀ r j,
    front m c (r + 1) j = front m c r j + ways m (j + r + 1) * c (j + r + 1)
  | 0, j => rfl
  | r + 1, j => by
    have e : j + 1 + r + 1 = j + (r + 1) + 1 := by omega
    rw [front, front_last m c r (j + 1), front, e]; omega
theorem front_congr (m : Nat) {c d : Nat → Nat} : ∀ {r j}, (∀ i, j ≤ i → c i = d i) → front m c r j = front m d r j
  | 0, j, h => by simp only [front, h j (Nat.le_refl j)]
  | r + 1, j, h => by
    simp only [front, h j (Nat.le_refl j), front_congr m (r := r) fun i hi => h i (Nat.le_of_succ_le hi)]
theorem pile_eq : ∀ m c, pile m c = front m c m 0
  | 0, c => by simp only [pile, front, ways, Nat.one_mul]
  | m + 1, c => by
    have last := front_last m c m 0
    rw [show 0 + m + 1 = m + 1 by omega, ways_above (Nat.lt_succ_self m), Nat.zero_mul, front, ways_zero] at last
    rw [pile, pile_eq m, pile_eq m c, front, front_shift, ways]
    omega

/-- `m` unknowns of one kind, of which any number has the least value. -/
theorem Count.equal {t : Kind} {x : Nat} {rest : List (Kind × Nat)} : ∀ {m d : Nat} {q : Rat} {c : Nat → Nat},
    (∀ i ≤ m, Count (List.replicate (d + (m - i)) (t, x + 1) ++ rest) (q - (i : Rat) * t.term x) (c i)) →
    Count (List.replicate m (t, x) ++ (List.replicate d (t, x + 1) ++ rest)) q (pile m c)
  | 0, d, q, c, h => by
    have := h 0 (Nat.le_refl 0)
    rwa [show q - ((0 : Nat) : Rat) * t.term x = q by grind] at this
  | m + 1, d, q, c, h => by
    rw [List.replicate_succ, List.cons_append]
    refine Count.split (Count.equal fun i hi => ?_) (Count.order List.perm_middle ?_)
    · have := h (i + 1) (by omega)
      rw [show d + (m + 1 - (i + 1)) = d + (m - i) by omega] at this
      rwa [show q - t.term x - (i : Rat) * t.term x = q - ((i + 1 : Nat) : Rat) * t.term x by
        rw [Rat.natCast_add]; grind]
    · refine Count.equal (d := d + 1) fun i hi => ?_
      have := h i (by omega)
      rwa [show d + (m + 1 - i) = d + 1 + (m - i) by omega] at this

/-- Evaluate a number before it is used. -/
noncomputable def forceNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  @Nat.rec (fun _ => α) (f 0) (fun k _ => f (Nat.succ k)) n
theorem forceNat_eq {α : Type} (n : Nat) (f : Nat → α) : forceNat n f = f n := by cases n <;> rfl
noncomputable def pick {α : Type} (b : Bool) (yes no : α) : α := @Bool.rec (fun _ => α) no yes b
theorem pick_true {α : Type} (x y : α) : pick true x y = x := rfl
theorem pick_false {α : Type} (x y : α) : pick false x y = y := rfl

/-- `a / b - w / d` in lowest terms, unless it is below zero. -/
noncomputable def less (a b w d : Nat) (k : Nat → Nat → Nat) : Nat :=
  forceNat (Nat.mul a d) fun p => forceNat (Nat.mul w b) fun r => pick (Nat.ble r p)
    (forceNat (Nat.sub p r) fun s => forceNat (Nat.mul b d) fun e => forceNat (Nat.gcd s e) fun g =>
      forceNat (Nat.div s g) fun s => forceNat (Nat.div e g) fun e => k s e) 0
theorem less_spec {P : Rat → Nat → Prop} {a b w d : Nat} {k : Nat → Nat → Nat} (hb : 0 < b) (hd : 0 < d)
    (no : ∀ q, q < 0 → P q 0) (yes : ∀ a b : Nat, 0 < b → P ((a : Rat) / b) (k a b)) :
    P ((a : Rat) / b - (w : Rat) / d) (less a b w d k) := by
  simp only [less, forceNat_eq]
  cases h : Nat.ble (Nat.mul w b) (Nat.mul a d) with
  | false =>
    have h : ¬w * b ≤ a * d := fun l => by rw [show Nat.ble (Nat.mul w b) (Nat.mul a d) = true from Nat.ble_eq.mpr l] at h; cases h
    have := (below (a := a) (c := w) hb hd).mpr (by omega)
    exact no _ (by grind)
  | true =>
    have h : w * b ≤ a * d := Nat.ble_eq.mp h
    have he : 0 < b * d := Nat.mul_pos hb hd
    have hg : 0 < Nat.gcd (a * d - w * b) (b * d) := Nat.gcd_pos_of_pos_right _ he
    obtain ⟨s, hs⟩ := Nat.gcd_dvd_left (a * d - w * b) (b * d)
    obtain ⟨e, hr⟩ := Nat.gcd_dvd_right (a * d - w * b) (b * d)
    have hs' : (a * d - w * b) / Nat.gcd (a * d - w * b) (b * d) = s := by
      conv => lhs; arg 1; rw [hs]
      exact Nat.mul_div_cancel_left s hg
    have he' : b * d / Nat.gcd (a * d - w * b) (b * d) = e := by
      conv => lhs; arg 1; rw [hr]
      exact Nat.mul_div_cancel_left e hg
    have pos : 0 < e := Nat.pos_of_ne_zero fun z => by rw [z, Nat.mul_zero] at hr; omega
    have eq : (a : Rat) / b - (w : Rat) / d = (s : Rat) / e := by
      have one : ((a * d - w * b : Nat) : Rat) / ((b * d : Nat) : Rat) = (s : Rat) / e :=
        (same he pos).mpr (by
          generalize Nat.gcd (a * d - w * b) (b * d) = g at hs hr
          rw [hs, hr, Nat.mul_right_comm, Nat.mul_comm (g * e) s, ← Nat.mul_assoc, Nat.mul_comm s g])
      have two : ((a * d - w * b : Nat) : Rat) = (a : Rat) * d - (w : Rat) * b := by
        have : ((a * d - w * b : Nat) : Rat) + ((w * b : Nat) : Rat) = ((a * d : Nat) : Rat) := by
          rw [← Rat.natCast_add, Nat.sub_add_cancel h]
        rw [Rat.natCast_mul, Rat.natCast_mul] at this; grind
      rw [← one, two, Rat.natCast_mul]
      have := cast_ne hb; have := cast_ne hd; grind
    show P _ (k ((a * d - w * b) / Nat.gcd (a * d - w * b) (b * d)) (b * d / Nat.gcd (a * d - w * b) (b * d)))
    rw [hs', he', eq]
    exact yes s e pos

noncomputable def pascal (n : Nat) : Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun k => @Nat.rec (fun _ => Nat) 1 (fun _ _ => 0) k)
    (fun _ ih k => @Nat.rec (fun _ => Nat) 1 (fun k _ => Nat.add (ih k) (ih (Nat.succ k))) k) n
theorem pascal_eq : ∀ n k, pascal n k = ways n k
  | 0, 0 | 0, _ + 1 | _ + 1, 0 => rfl
  | n + 1, k + 1 => by
    show Nat.add (pascal n k) (pascal n (k + 1)) = ways n k + ways n (k + 1)
    rw [pascal_eq, pascal_eq]; rfl

/-- How many of `m` equal unknowns have the value whose term is `w / d`. -/
noncomputable def spread (m w d : Nat) (k : Nat → Bool → Nat → Nat → Nat) (r : Nat) : Nat → Bool → Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Bool → Nat → Nat → Nat) (fun j any a b => Nat.mul (pascal m j) (k 0 any a b))
    (fun r ih j any a b => Nat.add (Nat.mul (pascal m j) (forceNat (Nat.succ r) fun r => k r any a b))
      (less a b w d fun a b => forceNat (Nat.succ j) fun j => ih j true a b)) r
theorem spread_spec {m w d : Nat} (hd : 0 < d) {k : Nat → Bool → Nat → Nat → Nat} {G : Nat → Bool → Rat → Nat → Prop}
    (no : ∀ r any q, q < 0 → G r any q 0) (yes : ∀ r any (a b : Nat), 0 < b → G r any ((a : Rat) / b) (k r any a b)) :
    ∀ r j any (a b : Nat), 0 < b → ∃ c, spread m w d k r j any a b = front m c r j ∧
      ∀ i ≤ r, G (r - i) (any || decide (0 < i)) ((a : Rat) / b - (i : Rat) * ((w : Rat) / d)) (c (j + i))
  | 0, j, any, a, b, hb => by
    refine ⟨fun _ => k 0 any a b, ?_, fun i hi => ?_⟩
    · show Nat.mul (pascal m j) (k 0 any a b) = _
      rw [pascal_eq]; rfl
    · obtain rfl : i = 0 := by omega
      have := yes 0 any a b hb
      rw [show (a : Rat) / b - ((0 : Nat) : Rat) * ((w : Rat) / d) = (a : Rat) / b by grind]
      simpa using this
  | r + 1, j, any, a, b, hb => by
    have ⟨c, e, h⟩ : ∃ c, (less a b w d fun a b => spread m w d k r (j + 1) true a b) = front m c r (j + 1) ∧
        ∀ i ≤ r, G (r - i) true ((a : Rat) / b - (w : Rat) / d - (i : Rat) * ((w : Rat) / d)) (c (j + 1 + i)) := by
      refine less_spec (P := fun q n => ∃ c, n = front m c r (j + 1) ∧
        ∀ i ≤ r, G (r - i) true (q - (i : Rat) * ((w : Rat) / d)) (c (j + 1 + i))) hb hd ?_ ?_
      · refine fun q hq => ⟨fun _ => 0, ?_, fun i _ => no _ _ _ ?_⟩
        · have : ∀ r j, front m (fun _ => 0) r j = 0 := by
            intro r; induction r with
            | zero => intro j; simp [front]
            | succ r ih => intro j; simp [front, ih]
          exact (this _ _).symm
        · have : (0 : Rat) ≤ (i : Rat) * ((w : Rat) / d) := Rat.mul_nonneg Rat.natCast_nonneg
            (Rat.div_def _ _ ▸ Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hd))))
          grind
      · intro a b hb
        obtain ⟨c, e, h⟩ := spread_spec hd no yes r (j + 1) true a b hb
        exact ⟨c, e, fun i hi => by simpa using h i hi⟩
    refine ⟨fun i => if i = j then k (r + 1) any a b else c i, ?_, fun i hi => ?_⟩
    · show Nat.add (Nat.mul (pascal m j) (forceNat (r + 1) fun r => k r any a b))
        (less a b w d fun a b => forceNat (j + 1) fun j => spread m w d k r j true a b) = _
      simp only [forceNat_eq]
      rw [e, pascal_eq, front, ite_eq_left rfl]
      exact congrArg _ (front_congr m fun i hi => (ite_eq_right (by omega)).symm)
    · cases i with
      | zero =>
        have := yes (r + 1) any a b hb
        rw [show (a : Rat) / b - ((0 : Nat) : Rat) * ((w : Rat) / d) = (a : Rat) / b by grind]
        simpa using this
      | succ i =>
        have := h i (by omega)
        rw [show j + 1 + i = j + (i + 1) by omega] at this
        show G _ _ _ (if j + (i + 1) = j then _ else c (j + (i + 1)))
        rw [ite_eq_right (by omega), show r + 1 - (i + 1) = r - i by omega, decide_eq_true (Nat.succ_pos i), Bool.or_true,
          show (a : Rat) / b - ((i + 1 : Nat) : Rat) * ((w : Rat) / d) = (a : Rat) / b - (w : Rat) / d - (i : Rat) * ((w : Rat) / d) by
            rw [Rat.natCast_add]; grind]
        exact this

/-- `ms` unknowns of the kinds `ts`, all with the same least value. -/
def many : List Kind → List Nat → Nat → List (Kind × Nat)
  | t :: ts, m :: ms, x => List.replicate m (t, x) ++ many ts ms x
  | _, _, _ => []
def sum (ms : List Nat) : Nat := ms.foldr (· + ·) 0

/-- Say for each kind how many unknowns have the value `x`. `k` counts the
others, and `n` is the count if there is none. -/
noncomputable def each (x n : Nat) (ts : List Kind) :
    List Nat → Bool → Nat → Nat → (List Nat → Nat → Nat → Nat) → Nat :=
  @List.rec Kind (fun _ => List Nat → Bool → Nat → Nat → (List Nat → Nat → Nat → Nat) → Nat)
    (fun _ any a b k => pick any (k [] a b) n)
    (fun t _ ih ms any a b k => @List.rec Nat (fun _ => Nat) 0 (fun m ms _ =>
      @Kind.rec (fun _ => Nat) (fun w v p => forceNat (Nat.mul v (Nat.pow x p)) fun d =>
        spread m w d (fun r any a b => ih ms any a b fun l => k (r :: l)) m 0 any a b) t) ms) ts
theorem Fits.many {x : Nat} (hx : 0 < x) : ∀ {ts : List Kind} {ms : List Nat}, (∀ t ∈ ts, t.Fine) → Fits (many ts ms x)
  | [], _, _ => fun _ h => nomatch h
  | _ :: _, [], _ => fun _ h => nomatch h
  | t :: ts, m :: ms, ok => fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · rw [List.eq_of_mem_replicate h]; exact ⟨ok t (.head _), hx⟩
    · exact Fits.many hx (fun t ht => ok t (.tail _ ht)) u h
theorem Fits.append {l r : List (Kind × Nat)} (hl : Fits l) (hr : Fits r) : Fits (l ++ r) := fun u hu =>
  (List.mem_append.mp hu).elim (hl u) (hr u)
theorem Count.negative {l : List (Kind × Nat)} {q : Rat} (ok : Fits l) (h : q < 0) : Count l q 0 := by
  cases l with
  | nil => exact Count.unfit (Rat.ne_of_lt h)
  | cons u l => exact Count.positive ok (List.cons_ne_nil u l) (Rat.le_of_lt h)

theorem each_spec {x n : Nat} (hx : 0 < x) : ∀ {ts : List Kind} {ms : List Nat} {any : Bool} {a b : Nat}
    {k : List Nat → Nat → Nat → Nat} (A : List (Kind × Nat)), (∀ t ∈ ts, t.Fine) → Fits A → ms.length = ts.length → 0 < b →
    (∀ l (a b : Nat), l.length = ts.length → 0 < b → sum l ≤ sum ms → (any = false → sum l < sum ms) →
      Count (A ++ many ts l (x + 1)) ((a : Rat) / b) (k l a b)) →
    (any = false → Count (A ++ many ts ms (x + 1)) ((a : Rat) / b) n) →
    Count (A ++ many ts ms x) ((a : Rat) / b) (each x n ts ms any a b k)
  | [], [], any, a, b, k, A, _, _, _, hb, yes, rest => by
    cases any with
    | true => exact yes [] a b rfl hb (Nat.le_refl _) (fun h => nomatch h)
    | false => exact rest rfl
  | t :: ts, m :: ms, any, a, b, k, A, ok, fits, len, hb, yes, rest => by
    have hd := (ok t (.head _)).under hx
    have oks := fun t ht => ok t (.tail _ ht)
    have fit (r : Nat) : Fits (List.replicate r (t, x + 1)) := fun u hu => by
      rw [List.eq_of_mem_replicate hu]; exact ⟨ok t (.head _), Nat.succ_pos x⟩
    have ⟨c, e, h⟩ := spread_spec (m := m) (w := t.w) hd
      (k := fun r any a b => each x n ts ms any a b fun l => k (r :: l))
      (G := fun r some q n => r ≤ m ∧ (some = false → r = m ∧ any = false ∧ q = (a : Rat) / b) ∧ (some = true → any = true ∨ r < m) →
        Count (List.replicate r (t, x + 1) ++ (A ++ many ts ms x)) q n)
      (fun r _ q hq _ => Count.negative (.append (fit r) (.append fits (.many hx oks))) hq)
      (fun r some a' b' hb' ⟨hr, one, more⟩ => by
        have order : ∀ z ns, (A ++ List.replicate r (t, x + 1) ++ many ts ns z).Perm
            (List.replicate r (t, x + 1) ++ (A ++ many ts ns z)) := fun z ns => by
          rw [← List.append_assoc]; exact List.perm_append_comm.append_right _
        refine Count.order (order x ms) (each_spec hx _ oks (.append fits (fit r)) (Nat.succ.inj len) hb' ?_ ?_)
        · intro l a b hl hb le less
          have := yes (r :: l) a b (congrArg (· + 1) hl) hb (Nat.add_le_add hr le) (fun h => by
            cases some with
            | false => obtain ⟨rfl, _⟩ := one rfl; exact Nat.add_lt_add_left (less rfl) _
            | true =>
              rcases more rfl with h' | h'
              · rw [h] at h'; cases h'
              · exact Nat.add_lt_add_of_lt_of_le h' le)
          rw [List.append_assoc]; exact this
        · intro h
          obtain ⟨rfl, h', e⟩ := one h
          rw [e, List.append_assoc]; exact rest h')
      m 0 any a b hb
    have all : Count (List.replicate m (t, x) ++ (List.replicate 0 (t, x + 1) ++ (A ++ many ts ms x))) ((a : Rat) / b)
        (pile m c) := Count.equal fun i hi => by
      have := h i hi ⟨Nat.sub_le m i, fun h => ?_, fun h => ?_⟩
      · rw [t.term_eq, Nat.zero_add]
        rwa [Nat.zero_add] at this
      · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
        obtain rfl : i = 0 := by omega
        exact ⟨Nat.sub_zero m, h.1, by grind⟩
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        exact h.imp_right fun _ => by omega
    show Count (A ++ (List.replicate m (t, x) ++ many ts ms x)) _ (forceNat (t.v * x ^ t.k) fun d =>
      spread m t.w d (fun r any a b => each x n ts ms any a b fun l => k (r :: l)) m 0 any a b)
    rw [forceNat_eq, e, ← pile_eq]
    refine Count.order ?_ all
    show (List.replicate m (t, x) ++ (A ++ many ts ms x)).Perm _
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

/-- The largest `r` with `r ^ k ≤ n`, bit by bit. -/
noncomputable def bits (k n i : Nat) : Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun r => r)
    (fun i ih r => forceNat (Nat.add r (Nat.pow 2 i)) fun s => ih (pick (Nat.ble (Nat.pow s k) n) s r)) i
theorem bits_spec {k n : Nat} : ∀ {i r : Nat}, r ^ k ≤ n → n < (r + 2 ^ i) ^ k → bits k n i r ^ k ≤ n ∧ n < (bits k n i r + 1) ^ k
  | 0, _, low, high => ⟨low, high⟩
  | i + 1, r, low, high => by
    show bits k n (i + 1) r ^ k ≤ n ∧ n < (bits k n (i + 1) r + 1) ^ k
    have e : bits k n (i + 1) r = bits k n i (pick (Nat.ble ((r + 2 ^ i) ^ k) n) (r + 2 ^ i) r) := by
      show (forceNat (r + 2 ^ i) fun s => bits k n i (pick (Nat.ble (s ^ k) n) s r)) = _
      rw [forceNat_eq]
    rw [e]
    cases h : Nat.ble ((r + 2 ^ i) ^ k) n with
    | true =>
      refine bits_spec (Nat.ble_eq.mp h) ?_
      rwa [pick_true, Nat.add_assoc, ← Nat.two_mul, ← Nat.pow_succ']
    | false =>
      rw [pick_false]
      refine bits_spec low (Nat.lt_of_not_le fun l => ?_)
      rw [Nat.ble_eq.mpr l] at h; cases h
noncomputable def root (k n : Nat) : Nat := pick (Nat.beq k 1) n (bits k n (Nat.succ (Nat.log2 n)) 0)
theorem root_spec {k n : Nat} (hk : 0 < k) : root k n ^ k ≤ n ∧ n < (root k n + 1) ^ k := by
  unfold root
  cases h : Nat.beq k 1 with
  | true => rw [Nat.eq_of_beq_eq_true h, pick_true, Nat.pow_one, Nat.pow_one]; exact ⟨Nat.le_refl n, Nat.lt_succ_self n⟩
  | false =>
    rw [pick_false]
    refine bits_spec (by rw [Nat.zero_pow hk]; exact Nat.zero_le n) ?_
    rw [Nat.zero_add]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.le_pow hk)
theorem root_eq {k n x : Nat} (hk : 0 < k) (h : x ^ k = n) : root k n = x := by
  subst h
  have ⟨low, high⟩ := root_spec (n := x ^ k) hk
  have := (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hk)).mp low
  have := (Nat.pow_lt_pow_iff_left (Nat.ne_of_gt hk)).mp high
  omega

/-- The one unknown that is left, if its value is whole. -/
noncomputable def single (a b low : Nat) (ts : List Kind) : List Nat → Nat :=
  @List.rec Kind (fun _ => List Nat → Nat) (fun _ => 0)
    (fun t _ ih ms => @List.rec Nat (fun _ => Nat) 0 (fun m ms _ => pick (Nat.beq m 0) (ih ms)
      (@Kind.rec (fun _ => Nat) (fun w v k => forceNat (Nat.mul w b) fun y => forceNat (Nat.mul v a) fun z =>
        forceNat (Nat.div y z) fun r => forceNat (root k r) fun x =>
          pick (Nat.beq (Nat.mul (Nat.pow x k) z) y) (pick (Nat.ble low x) 1 0) 0) t)) ms) ts
theorem Count.one {t : Kind} (ht : t.Fine) {a b low : Nat} (ha : 0 < a) (hb : 0 < b) (hl : 0 < low) :
    Count [(t, low)] ((a : Rat) / b) (pick (Nat.beq (root t.k (t.w * b / (t.v * a)) ^ t.k * (t.v * a)) (t.w * b))
      (pick (Nat.ble low (root t.k (t.w * b / (t.v * a)))) 1 0) 0) := by
  have pos : 0 < t.v * a := Nat.mul_pos ht.2.1 ha
  have key : ∀ x, 0 < x → ((a : Rat) / b - t.term x = 0 ↔ x ^ t.k * (t.v * a) = t.w * b) := fun x hx => by
    have := same (a := a) (c := t.w) hb (ht.under hx)
    rw [t.term_eq]
    constructor
    · intro h
      have := this.mp (by grind)
      rw [← this]; grind
    · intro h
      have := this.mpr (by rw [← h]; grind)
      grind
  have found : ∀ x, x ^ t.k * (t.v * a) = t.w * b → root t.k (t.w * b / (t.v * a)) = x := fun x h =>
    root_eq ht.2.2 (by rw [← h, Nat.mul_div_cancel _ pos])
  have read : ∀ xs, Sol [(t, low)] ((a : Rat) / b) xs ↔ ∃ x, xs = [x] ∧ low ≤ x ∧ x ^ t.k * (t.v * a) = t.w * b := fun xs => by
    match xs with
    | [] => simp [Sol]
    | [x] =>
      simp only [Sol, List.cons.injEq, and_true]
      constructor
      · exact fun ⟨h, e⟩ => ⟨x, rfl, h, (key x (Nat.lt_of_lt_of_le hl h)).mp e⟩
      · rintro ⟨_, rfl, h, e⟩
        exact ⟨h, (key x (Nat.lt_of_lt_of_le hl h)).mpr e⟩
    | _ :: _ :: _ => simp [Sol]
  generalize root t.k (t.w * b / (t.v * a)) = x at found
  cases h : Nat.beq (x ^ t.k * (t.v * a)) (t.w * b) with
  | false =>
    refine Has.none fun xs s => ?_
    obtain ⟨y, _, _, e⟩ := (read xs).mp s
    rw [found y e, e, Nat.beq_refl] at h
    cases h
  | true =>
    have h := Nat.eq_of_beq_eq_true h
    rw [pick_true]
    cases g : Nat.ble low x with
    | false =>
      refine Has.none fun xs s => ?_
      obtain ⟨y, _, l, e⟩ := (read xs).mp s
      rw [← found y e] at l
      rw [Nat.ble_eq.mpr l] at g; cases g
    | true =>
      refine Has.one [x] fun xs => (read xs).trans ?_
      constructor
      · rintro ⟨y, rfl, _, e⟩
        rw [found y e]
      · rintro rfl
        exact ⟨x, rfl, Nat.ble_eq.mp g, h⟩
theorem many_none {x : Nat} : ∀ {ts : List Kind} {ms : List Nat}, sum ms = 0 → many ts ms x = []
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | t :: ts, m :: ms, h => by
    have h : m + sum ms = 0 := h
    obtain rfl : m = 0 := by omega
    show many ts ms x = []
    exact many_none (by omega)
theorem many_some {x : Nat} : ∀ {ts : List Kind} {ms : List Nat}, ms.length = ts.length → many ts ms x = [] → sum ms = 0
  | [], [], _, _ => rfl
  | t :: ts, m :: ms, len, h => by
    have ⟨hm, hr⟩ := List.append_eq_nil_iff.mp h
    show m + sum ms = 0
    have := congrArg List.length hm
    rw [List.length_replicate] at this
    rw [many_some (Nat.succ.inj len) hr, this]; rfl
theorem single_spec {a b low : Nat} (ha : 0 < a) (hb : 0 < b) (hl : 0 < low) : ∀ {ts : List Kind} {ms : List Nat},
    (∀ t ∈ ts, t.Fine) → ms.length = ts.length → sum ms = 1 → Count (many ts ms low) ((a : Rat) / b) (single a b low ts ms)
  | [], [], _, _, h => nomatch h
  | t :: ts, m :: ms, ok, len, h => by
    have h : m + sum ms = 1 := h
    show Count (List.replicate m (t, low) ++ many ts ms low) _ (pick (Nat.beq m 0) (single a b low ts ms) _)
    cases g : Nat.beq m 0 with
    | true =>
      obtain rfl := Nat.eq_of_beq_eq_true g
      exact single_spec ha hb hl (fun t ht => ok t (.tail _ ht)) (Nat.succ.inj len) (by omega)
    | false =>
      obtain rfl : m = 1 := by
        cases m with
        | zero => cases g
        | succ m => omega
      rw [many_none (by omega), pick_false]
      simp only [forceNat_eq]
      exact Count.one (ok t (.head _)) ha hb hl

/-- A bound for the sum of the terms times `V * x ^ p`. -/
noncomputable def weigh (V : Nat) (ts : List Kind) : List Nat → Nat :=
  @List.rec Kind (fun _ => List Nat → Nat) (fun _ => 0)
    (fun t _ ih ms => @List.rec Nat (fun _ => Nat) 0 (fun m ms _ =>
      Nat.add (Nat.mul m (Nat.succ (Nat.div (Nat.pred (Nat.mul t.w V)) t.v))) (ih ms)) ms) ts
theorem weigh_spec {V p x : Nat} (hV : 0 < V) (hx : 0 < x) : ∀ {ts : List Kind} {ms : List Nat},
    (∀ t ∈ ts, t.Fine ∧ p ≤ t.k) → top (many ts ms x) ≤ (weigh V ts ms : Rat) / ((V * x ^ p : Nat) : Rat)
  | [], _, _ | _ :: _, [], _ => by
    show (0 : Rat) ≤ ((0 : Nat) : Rat) / _
    rw [Rat.div_def]; grind
  | t :: ts, m :: ms, ok => by
    have ⟨ht, hp⟩ := ok t (.head _)
    have hr := weigh_spec (p := p) hV hx (ms := ms) fun t ht => ok t (.tail _ ht)
    have below' : 0 < V * x ^ p := Nat.mul_pos hV (Nat.pow_pos hx)
    let u := (t.w * V).pred / t.v + 1
    have hu : t.w * V ≤ u * t.v := by
      have : 0 < t.w * V := Nat.mul_pos ht.1 hV
      have := Nat.div_add_mod (t.w * V).pred t.v
      have := Nat.mod_lt (t.w * V).pred ht.2.1
      show _ ≤ ((t.w * V).pred / t.v + 1) * t.v
      rw [Nat.succ_mul, Nat.mul_comm _ t.v, Nat.pred_eq_sub_one] at *
      omega
    have one : t.term x ≤ (u : Rat) / ((V * x ^ p : Nat) : Rat) := by
      rw [t.term_eq]
      refine Rat.not_lt.mp fun h => ?_
      have := (below below' (ht.under hx)).mp h
      have := Nat.mul_le_mul hu (Nat.pow_le_pow_right hx hp)
      have e : t.w * (V * x ^ p) = t.w * V * x ^ p := (Nat.mul_assoc ..).symm
      have e' : u * (t.v * x ^ t.k) = u * t.v * x ^ t.k := (Nat.mul_assoc ..).symm
      omega
    have : ∀ m : Nat, top (List.replicate m (t, x) ++ many ts ms x) ≤
        ((m * u + weigh V ts ms : Nat) : Rat) / ((V * x ^ p : Nat) : Rat) := fun m => by
      induction m with
      | zero => rw [Nat.zero_mul, Nat.zero_add]; exact hr
      | succ m ih =>
        show t.term x + top (List.replicate m (t, x) ++ many ts ms x) ≤ _
        have : (((m + 1) * u + weigh V ts ms : Nat) : Rat) / ((V * x ^ p : Nat) : Rat) =
            (u : Rat) / ((V * x ^ p : Nat) : Rat) + ((m * u + weigh V ts ms : Nat) : Rat) / ((V * x ^ p : Nat) : Rat) := by
          rw [show (m + 1) * u + weigh V ts ms = u + (m * u + weigh V ts ms) by rw [Nat.succ_mul]; omega, Rat.natCast_add]
          have := cast_ne below'; grind
        rw [this]; grind
    exact this m

/-- `n` comes from the values above. Go down through `2 ^ d` values from `x`. -/
noncomputable def full (f : Nat → Nat → Nat) (d : Nat) : Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat) f
    (fun d ih x n => forceNat (Nat.add x (Nat.pow 2 d)) fun y => forceNat (ih y n) fun n => ih x n) d
/-- The same for `r` values. Halves keep the kernel from going deep. -/
noncomputable def loop (f : Nat → Nat → Nat) (d : Nat) : Nat → Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat) (fun _ _ n => n)
    (fun d ih r x n => pick (Nat.ble (Nat.pow 2 d) r) (forceNat (Nat.sub r (Nat.pow 2 d)) fun r =>
      forceNat (Nat.add x (Nat.pow 2 d)) fun y => forceNat (ih r y n) fun n => full f d x n) (ih r x n)) d
theorem full_spec {P : Nat → Nat → Prop} {f : Nat → Nat → Nat} {low : Nat}
    (step : ∀ x n, low ≤ x → P (x + 1) n → P x (f x n)) : ∀ d x n, low ≤ x → P (x + 2 ^ d) n → P x (full f d x n)
  | 0, x, n, l, h => step x n l h
  | d + 1, x, n, l, h => by
    show P x (forceNat (x + 2 ^ d) fun y => forceNat (full f d y n) fun n => full f d x n)
    rw [forceNat_eq, forceNat_eq]
    refine full_spec step d x _ l (full_spec step d _ n (Nat.le_trans l (Nat.le_add_right ..)) ?_)
    rwa [Nat.add_assoc, ← Nat.two_mul, ← Nat.pow_succ']
theorem loop_spec {P : Nat → Nat → Prop} {f : Nat → Nat → Nat} {low : Nat}
    (step : ∀ x n, low ≤ x → P (x + 1) n → P x (f x n)) : ∀ d r x n, low ≤ x → r < 2 ^ d → P (x + r) n → P x (loop f d r x n)
  | 0, r, x, n, _, hr, h => by obtain rfl : r = 0 := by omega
                               exact h
  | d + 1, r, x, n, l, hr, h => by
    show P x (pick (Nat.ble (2 ^ d) r) (forceNat (r - 2 ^ d) fun r =>
      forceNat (x + 2 ^ d) fun y => forceNat (loop f d r y n) fun n => full f d x n) (loop f d r x n))
    cases g : Nat.ble (2 ^ d) r with
    | true =>
      have := Nat.ble_eq.mp g
      rw [pick_true, forceNat_eq, forceNat_eq, forceNat_eq]
      refine full_spec step d x _ l (loop_spec step d _ _ n (Nat.le_trans l (Nat.le_add_right ..)) (by rw [Nat.pow_succ] at hr; omega) ?_)
      rwa [show x + 2 ^ d + (r - 2 ^ d) = x + r by omega]
    | false =>
      exact loop_spec step d r x n l (Nat.lt_of_not_le fun h => by rw [Nat.ble_eq.mpr h] at g; cases g) h

section
variable (ts : List Kind) (V p : Nat)
/-- The solutions of `ms` unknowns with the sum `a / b` and no value below `low`. -/
noncomputable def solve (fuel : Nat) : List Nat → Nat → Nat → Nat → Nat :=
  @Nat.rec (fun _ => List Nat → Nat → Nat → Nat → Nat) (fun _ a _ _ => pick (Nat.beq a 0) 1 0)
    (fun fuel ih ms a b low => forceNat (sum ms) fun s => pick (Nat.ble s fuel) (ih ms a b low)
      (pick (Nat.beq a 0) 0 (pick (Nat.beq s 1) (single a b low ts ms)
        (forceNat (Nat.sub (Nat.succ (root p (Nat.div (Nat.mul (weigh V ts ms) b) (Nat.mul V a)))) low) fun r =>
          loop (fun x n => forceNat (Nat.succ x) fun y => each x n ts ms false a b fun l a b => ih l a b y)
            (Nat.succ (Nat.log2 r)) r low 0)))) fuel

variable {ts V p}
theorem solve_spec (hV : 0 < V) (hp : 0 < p) (ok : ∀ t ∈ ts, t.Fine ∧ p ≤ t.k) :
    ∀ (fuel : Nat) (ms : List Nat) (a b low : Nat), ms.length = ts.length → sum ms ≤ fuel → 0 < b → 0 < low →
      Count (many ts ms low) ((a : Rat) / b) (solve ts V p fuel ms a b low)
  | 0, ms, a, b, low, _, hs, hb, _ => by
    rw [many_none (by omega)]
    show Count [] _ (pick (Nat.beq a 0) 1 0)
    cases h : Nat.beq a 0 with
    | true =>
      obtain rfl := Nat.eq_of_beq_eq_true h
      exact Count.empty (by rw [Rat.div_def]; grind)
    | false =>
      refine Count.unfit fun e => ?_
      have := (same (a := a) (c := 0) hb Nat.one_pos).mp (by rw [e, Rat.div_def]; grind)
      obtain rfl : a = 0 := by omega
      cases h
  | fuel + 1, ms, a, b, low, len, hs, hb, hl => by
    have oks := fun t ht => (ok t ht).1
    show Count _ _ (forceNat (sum ms) fun s => pick (Nat.ble s fuel) (solve ts V p fuel ms a b low)
      (pick (Nat.beq a 0) 0 (pick (Nat.beq s 1) (single a b low ts ms)
        (forceNat (root p (weigh V ts ms * b / (V * a)) + 1 - low) fun r =>
          loop (fun x n => forceNat (x + 1) fun y => each x n ts ms false a b fun l a b => solve ts V p fuel l a b y)
            (r.log2 + 1) r low 0))))
    simp only [forceNat_eq]
    cases h : Nat.ble (sum ms) fuel with
    | true => exact solve_spec hV hp ok fuel ms a b low len (Nat.ble_eq.mp h) hb hl
    | false =>
      have hs' : ¬sum ms ≤ fuel := fun l => by rw [Nat.ble_eq.mpr l] at h; cases h
      have fits := Fits.many hl (ms := ms) oks
      rw [pick_false]
      cases h0 : Nat.beq a 0 with
      | true =>
        obtain rfl := Nat.eq_of_beq_eq_true h0
        exact Count.positive fits (fun e => hs' (by rw [many_some len e]; exact Nat.zero_le _)) (by rw [Rat.div_def]; grind)
      | false =>
        have ha : 0 < a := Nat.pos_of_ne_zero fun e => by rw [e] at h0; cases h0
        rw [pick_false]
        cases h1 : Nat.beq (sum ms) 1 with
        | true => exact single_spec ha hb hl oks len (Nat.eq_of_beq_eq_true h1)
        | false =>
          rw [pick_false]
          refine loop_spec (P := fun x n => Count (many ts ms x) ((a : Rat) / b) n) (low := low)
            (fun x n hx h => ?_) _ _ low 0 (Nat.le_refl low) Nat.lt_log2_self ?_
          · have hx : 0 < x := Nat.lt_of_lt_of_le hl hx
            exact each_spec hx [] oks (fun _ h => nomatch h) len hb (fun l a b hl hb _ less =>
              solve_spec hV hp ok fuel l a b (x + 1) (by omega) (by have := less rfl; omega) hb (Nat.succ_pos x)) fun _ => h
          · let r := root p (weigh V ts ms * b / (V * a))
            have hx : r + 1 ≤ low + (r + 1 - low) := by omega
            show Count (many ts ms (low + (r + 1 - low))) _ 0
            generalize low + (r + 1 - low) = x at hx
            have pos : 0 < x := by omega
            have := weigh_spec (p := p) (ms := ms) hV pos ok
            refine Count.beyond (.many pos oks) (Rat.not_le.mp fun h => absurd (Rat.le_trans h this) (Rat.not_le.mpr ?_))
            refine (below (Nat.mul_pos hV (Nat.pow_pos pos)) hb).mpr ?_
            have := (root_spec (n := weigh V ts ms * b / (V * a)) hp).2
            have := Nat.lt_of_lt_of_le this (Nat.pow_le_pow_left hx p)
            have := (Nat.div_lt_iff_lt_mul (Nat.mul_pos hV ha)).mp this
            rwa [show a * (V * x ^ p) = x ^ p * (V * a) by rw [Nat.mul_comm a, Nat.mul_comm (x ^ p), Nat.mul_right_comm]]
end

/-- `n` is the number of solutions of a sum of the terms `l` in any order. -/
theorem count {P : List Nat → Prop} {l ts : List Kind} {ms : List Nat} {a b n : Nat} {q : Rat} (V p : Nat)
    (reads : ∀ x, Sol (l.map (·, 1)) q x ↔ P x) (sum_eq : q = (a : Rat) / b)
    (ok : (decide (0 < V ∧ 0 < p ∧ 0 < b ∧ ms.length = ts.length ∧ (many ts ms 1).Perm (l.map (·, 1))) &&
      ts.all fun t => decide (t.Fine ∧ p ≤ t.k)) = true)
    (h : solve ts V p (sum ms) ms a b 1 = n) : Has P n := by
  obtain ⟨ok, kinds⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hV, hp, hb, len, order⟩ := of_decide_eq_true ok
  have := solve_spec hV hp (fun t ht => of_decide_eq_true (List.all_eq_true.mp kinds t ht)) (sum ms) ms a b 1 len
    (Nat.le_refl _) hb Nat.one_pos
  rw [h, ← sum_eq] at this
  exact Has.map id id (fun x h => ⟨(reads x).mp h, rfl⟩) (fun x h => ⟨(reads x).mpr h, rfl⟩) (Count.order order this)

end Nietslov.Fractions
