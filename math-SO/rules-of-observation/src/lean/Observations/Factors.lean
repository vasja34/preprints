import Observations.Operators

/-! Successive factorizations of a difference. -/
namespace Observations.Signed
open Term Form Run

variable {n m : Nat} {f g : Term → Term} {d e x h : Term}

/-- A recursive polynomial bound for functions on written assemblies.
    At each base t the difference has a quotient of one lower bound.
    Neither coordinates nor division in a field are involved. -/
def DegreeAtMost : Nat → (Term → Term) → Prop
  | 0, f => ∀ t z, f z ≃ₛ f t
  | n + 1, f => ∀ t, ∃ q : Term → Term, DegreeAtMost n q ∧
      ∀ z, gap (f z) (f t) ≃ₛ act (gap z t) (q z)

theorem degree_constant (n : Nat) (u : Term) : DegreeAtMost n (fun _ => u) := by
  induction n generalizing u with
  | zero => exact fun _ _ => .refl _
  | succ n ih =>
    exact fun _ => ⟨fun _ => c, ih c, fun _ => (opposite u).trans (act_neutral _).symm⟩

theorem degree_congr (hf : DegreeAtMost n f) (eq : ∀ z, f z ≃ₛ g z) :
    DegreeAtMost n g := by
  cases n with
  | zero => exact fun t z => (eq z).symm.trans ((hf t z).trans (eq t))
  | succ n =>
    intro t
    obtain ⟨q, hq, data⟩ := hf t
    exact ⟨q, hq, fun z =>
      (Eqv.pair (eq z).symm (mirror_congr (eq t).symm)).trans (data z)⟩

theorem degree_raise (hf : DegreeAtMost n f) : DegreeAtMost (n + 1) f := by
  induction n generalizing f with
  | zero => exact degree_congr (degree_constant 1 (f c)) (fun z => hf z c)
  | succ n ih =>
    intro t
    obtain ⟨q, hq, data⟩ := hf t
    exact ⟨q, ih hq, data⟩

theorem degree_weaken (hf : DegreeAtMost n f) (le : n ≤ m) : DegreeAtMost m f := by
  induction le with
  | refl => exact hf
  | step _ ih => exact degree_raise ih

theorem degree_variable : DegreeAtMost 1 (fun z => z) := by
  intro t
  refine ⟨fun _ => a, degree_constant _ _, fun z => ?_⟩
  rw [act_mark]
  exact .refl _

theorem degree_join (hf : DegreeAtMost n f) (hg : DegreeAtMost n g) :
    DegreeAtMost n (fun z => f z ◇ g z) := by
  induction n generalizing f g with
  | zero => exact fun t z => .pair (hf t z) (hg t z)
  | succ n ih =>
    intro t
    obtain ⟨q, hq, qeq⟩ := hf t
    obtain ⟨r, hr, req⟩ := hg t
    refine ⟨fun z => q z ◇ r z, ih hq hr, fun z => ?_⟩
    exact (shuffle (f z) (g z) (mirror (f t)) (mirror (g t))).trans
      ((Eqv.pair (qeq z) (req z)).trans (join_data _ _ _).symm)

theorem degree_mirror (hf : DegreeAtMost n f) :
    DegreeAtMost n (fun z => mirror (f z)) := by
  induction n generalizing f with
  | zero => exact fun t z => mirror_congr (hf t z)
  | succ n ih =>
    intro t
    obtain ⟨q, hq, data⟩ := hf t
    exact ⟨fun z => mirror (q z), ih hq, fun z =>
      (mirror_congr (data z)).trans (must_reverse (lawful _) _).symm⟩

theorem gap_action (u x y : Term) :
    gap (act u x) (act u y) ≃ₛ act u (gap x y) :=
  (Eqv.pair (.refl _) (must_reverse (lawful u) y).symm).trans (join_data _ _ _).symm

theorem degree_scale (u : Term) (hf : DegreeAtMost n f) :
    DegreeAtMost n (fun z => act u (f z)) := by
  induction n generalizing f with
  | zero => exact fun t z => change_data u (hf t z)
  | succ n ih =>
    intro t
    obtain ⟨q, hq, data⟩ := hf t
    exact ⟨fun z => act u (q z), ih hq, fun z => (gap_action u _ _).trans
      ((change_data _ (data z)).trans (same_order (lawful _) (lawful _) _))⟩

theorem gap_product (x y u v : Term) :
    gap (act x y) (act u v) ≃ₛ act (gap x u) y ◇ act u (gap y v) :=
  (gap_chain _ (act u y) _).symm.trans (.pair
    (.pair (.refl _) (acted_mirror u y).symm) (gap_action _ _ _))

/-- Use the factorization of f at t and the (weakened) one of g.
    Only the first factor's bound needs to decrease for the induction. -/
theorem degree_product (hf : DegreeAtMost n f) (hg : DegreeAtMost m g) :
    DegreeAtMost (n + m) (fun z => act (f z) (g z)) := by
  induction n generalizing f with
  | zero =>
    rw [Nat.zero_add]
    exact degree_congr (degree_scale (f c) hg) (fun z => change_code (hf z c) _)
  | succ n ih =>
    rw [Nat.succ_add]
    intro t
    obtain ⟨q, hq, qeq⟩ := hf t
    obtain ⟨r, hr, req⟩ := degree_raise hg t
    have hscale := degree_weaken (degree_scale (f t) hr) (Nat.le_add_left m n)
    refine ⟨fun z => act (q z) (g z) ◇ act (f t) (r z),
      degree_join (ih hq) hscale, fun z => ?_⟩
    have first := (change_code (qeq z) (g z)).trans (nesting_action _ _ _)
    have second := (change_data (f t) (req z)).trans
      (same_order (lawful (f t)) (lawful (gap z t)) _)
    exact (gap_product _ _ _ _).trans
      ((Eqv.pair first second).trans (join_data _ _ _).symm)

/-- One more distinct zero than the bound forces the function to vanish
    everywhere. The induction discards the base root before cancellation. -/
theorem enough_roots {L : List Term} (hf : DegreeAtMost n f) (sep : Distinct L)
    (enough : n < L.length) (roots : ∀ z ∈ L, f z ≃ₛ c) : ∀ z, f z ≃ₛ c := by
  induction n generalizing f L with
  | zero =>
    cases L with
    | nil => exact False.elim (Nat.not_lt_zero _ enough)
    | cons t L => exact fun z => (hf t z).trans (roots t (List.mem_cons_self ..))
  | succ n ih =>
    cases L with
    | nil => exact False.elim (Nat.not_lt_zero _ enough)
    | cons t L =>
      have ht := roots t (List.mem_cons_self ..)
      obtain ⟨fresh, rest⟩ := List.pairwise_cons.mp sep
      obtain ⟨q, hq, factor⟩ := hf t
      have zeros (z : Term) (hz : z ∈ L) : q z ≃ₛ c := by
        have rt := roots z (List.mem_cons_of_mem _ hz)
        have vanishes := (factor z).symm.trans ((offset_zero _ _).mpr (rt.trans ht.symm))
        exact ((no_zero _ _).mp vanishes).resolve_left
          (fun eq => fresh z hz ((offset_zero _ _).mp eq).symm)
      have all := ih hq rest (Nat.lt_of_succ_lt_succ enough) zeros
      intro z
      have zero := (factor z).trans ((change_data _ (all z)).trans (act_neutral _))
      exact ((offset_zero _ _).mp zero).trans ht

end Observations.Signed
