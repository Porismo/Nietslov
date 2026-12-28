/-! A list of numbers in which equal ones count together. The order of a list does
not matter to the theories below, so lists with the same numbers are one state
of a table. -/
namespace Nietslov.Table

/-- Each number and how often it occurs. -/
abbrev Classes := List (Nat × Nat)

def each : Classes → List Nat
  | [] => []
  | p :: l => List.replicate p.2 p.1 ++ each l

/-- One number more. -/
noncomputable def put (a : Nat) : Classes → Classes :=
  @List.rec (Nat × Nat) (fun _ => Classes) [(a, 1)] fun p l more =>
    pass (pass (p :: more) (Nat.ble a p.1) ((a, 1) :: p :: l)) (Nat.beq a p.1) ((a, Nat.succ p.2) :: l)

/-- One number less. -/
noncomputable def less (m : Nat) : Classes → Classes :=
  @List.rec (Nat × Nat) (fun _ => Classes) [] fun p l more =>
    pass (p :: more) (Nat.beq m p.1) (pass ((m, Nat.pred p.2) :: l) (Nat.ble p.2 1) (pass l (Nat.beq p.2 0) more))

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

noncomputable def classes : List Nat → Classes := @List.rec Nat (fun _ => Classes) [] fun m _ more => put m more

theorem each_classes (M : List Nat) : (each (classes M)).Perm M := by
  induction M with
  | nil => exact .refl _
  | cons m M ih => exact (each_put m _).trans (ih.cons m)

end Nietslov.Table
