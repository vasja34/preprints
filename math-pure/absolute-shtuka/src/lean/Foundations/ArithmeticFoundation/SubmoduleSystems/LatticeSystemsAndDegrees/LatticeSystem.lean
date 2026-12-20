-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.OverValuationCondition
public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.IntegralIdentityIdentity
import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

structure LatticeSystem (R : Type) [CommRing R] extends CompleteMeasuredSubmoduleSystem.{u} R where
  o : toSubmoduleSystem.Sub Unit
  L : ∀ (ι : Type) [Fintype ι], Sublattice (toSubmoduleSystem.Sub ι)
  pow_mem : ∀ ι [Fintype ι], o.pow ι ∈ L ι
  fin : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, rel A (o.pow ι) ≠ ∞ ∧ rel (o.pow ι) A ≠ ∞
  inf_comap_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A ⊓ B.comap t ∈ L ι
  map_sup_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A.map t ⊔ B ∈ L κ
  map_mem' : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R), t * s = 1 →
    (∀ A ∈ L ι, A.map t ∈ L κ) ∧ ∀ A ∈ L ι, A.comap s ∈ L κ
  directSum_mem : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ A ∈ L ι, ∀ B ∈ L κ, A.directSum B ∈ L (ι ⊕ κ)
  closed : ∀ {ι} [Fintype ι] (A : ℕ → toSubmoduleSystem.Sub ι) (B), (∀ n, A n ∈ L ι) →
    Tendsto (fun n => rel (A n) B + rel B (A n)) atTop (𝓝 0) → B ∈ L ι
  shift : ℝ → ∀ (ι : Type) [Fintype ι], L ι ≃o L ι
  shift_add : ∀ s t ι [Fintype ι] A, shift (s + t) ι A = shift s ι (shift t ι A)
  rel_shift_shift : ∀ s ι [Fintype ι] (A B : L ι), rel (shift s ι A).1 (shift s ι B).1 = rel A.1 B.1
  pow_le_shift_and_rel_eq : ∀ s ι [Fintype ι], 0 ≤ s → o.pow ι ≤ (shift s ι ⟨_, pow_mem ι⟩).1 ∧
    rel (shift s ι ⟨_, pow_mem ι⟩).1 (o.pow ι) = ENNReal.ofReal (s * Fintype.card ι)
  shift_map_sup : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s κ ⟨_, map_sup_mem t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1.map t ⊔ (shift s κ B).1
  shift_inf_comap : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s ι ⟨_, inf_comap_mem t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1 ⊓ (shift s κ B).1.comap t
  shift_map_and_comap : ∀ r {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R)
    (h : t * s = 1) (A : L ι), (shift r κ ⟨_, (map_mem' t s h).1 A.1 A.2⟩).1 = (shift r ι A).1.map t ∧
      (shift r κ ⟨_, (map_mem' t s h).2 A.1 A.2⟩).1 = (shift r ι A).1.comap s
  shift_directSum : ∀ r {ι κ} [Fintype ι] [Fintype κ] (A : L ι) (B : L κ),
    (shift r (ι ⊕ κ) ⟨_, directSum_mem A.1 A.2 B.1 B.2⟩).1 = (shift r ι A).1.directSum (shift r κ B).1

namespace LatticeSystem
variable {R : Type} [CommRing R] (N : LatticeSystem.{u} R) (ι : Type) [Fintype ι]
def logIndex {ι : Type} [Fintype ι] (A : N.toSubmoduleSystem.Sub ι) : ℝ :=
  (N.rel A (N.o.pow ι)).toReal - (N.rel (N.o.pow ι) A).toReal
section Basic
variable {N ι} {A B : N.toSubmoduleSystem.Sub ι}
private theorem rel_distinct_lattice_system (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) : N.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin A hA).1, (N.fin B hB).2⟩) (N.rel_bound_trans A _ B)
private theorem rel_identity_lattice_system {D : N.toSubmoduleSystem.Sub ι} (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (hD : D ∈ N.L ι) (h : D ≤ A)
    (h' : D ≤ B) : (N.rel A B).toReal - (N.rel B A).toReal = (N.rel A D).toReal - (N.rel B D).toReal := by
  have hAB := (N.L ι).inf_mem hA hB
  have e := N.rel_add (le_inf h h') inf_le_left
  have e' := N.rel_add (le_inf h h') inf_le_right
  rw [N.rel_inf] at e
  rw [show N.rel B (A ⊓ B) = N.rel B A by rw [inf_comm, N.rel_inf]] at e'
  rw [e, e', ENNReal.toReal_add (rel_distinct_lattice_system hA hB) (rel_distinct_lattice_system hAB hD), ENNReal.toReal_add (rel_distinct_lattice_system hB hA) (rel_distinct_lattice_system hAB hD)]
  ring
private theorem integral_identity_eq_rel_lattice_systems_and_degrees (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) :
    N.logIndex A - N.logIndex B = (N.rel A B).toReal - (N.rel B A).toReal := by
  have ho := N.pow_mem ι
  have hD := (N.L ι).inf_mem ((N.L ι).inf_mem hA hB) ho
  have submoduleSubfieldLatticeSystem : A ⊓ B ⊓ N.o.pow ι ≤ A := inf_le_left.trans inf_le_left
  have linearIndependentLatticeSystem : A ⊓ B ⊓ N.o.pow ι ≤ B := inf_le_left.trans inf_le_right
  rw [logIndex, logIndex, rel_identity_lattice_system hA ho hD submoduleSubfieldLatticeSystem inf_le_right, rel_identity_lattice_system hB ho hD linearIndependentLatticeSystem inf_le_right, rel_identity_lattice_system hA hB hD submoduleSubfieldLatticeSystem linearIndependentLatticeSystem]
  ring
private theorem integral_identity_eq_rel_lattice_system (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.logIndex A - N.logIndex B = (N.rel A B).toReal := by
  rw [integral_identity_eq_rel_lattice_systems_and_degrees hA hB, N.rel_eq_zero_of_le h, ENNReal.toReal_zero, sub_zero]
private theorem rel_eq_enn_real_lattice_systems_and_degrees (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.rel A B = ENNReal.ofReal (N.logIndex A - N.logIndex B) := by
  rw [integral_identity_eq_rel_lattice_system hA hB h, ENNReal.ofReal_toReal (rel_distinct_lattice_system hA hB)]
private theorem shift_eq_a (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, add_zero])
private theorem integral_identity_identity_lattice_systems_and_degrees (s : ℝ) (A : N.L ι) :
    N.logIndex (N.shift s ι A).1 = N.logIndex A.1 + N.logIndex (N.shift s ι ⟨_, N.pow_mem ι⟩).1 := by
  have h := integral_identity_eq_rel_lattice_systems_and_degrees (N.shift s ι A).2 (N.shift s ι ⟨_, N.pow_mem ι⟩).2
  rw [N.rel_shift_shift, N.rel_shift_shift] at h
  rw [logIndex.eq_1 N A.1, ← h, sub_add_cancel]
private theorem integral_identity_identity_lattice_system {s : ℝ} (hs : 0 ≤ s) (A : N.L ι) :
    N.logIndex (N.shift s ι A).1 = N.logIndex A.1 + s * Fintype.card ι := by
  obtain ⟨h, h'⟩ := N.pow_le_shift_and_rel_eq s ι hs
  rw [integral_identity_identity_lattice_systems_and_degrees, logIndex.eq_1 N (N.shift s ι _).1, h', N.rel_eq_zero_of_le h, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_zero, sub_zero]
end Basic
variable {N ι} in
theorem add_identity_lattice_system (A B : N.L ι) : N.logIndex (A ⊔ B).1 + N.logIndex (A ⊓ B).1 = N.logIndex A.1 + N.logIndex B.1 := by
  have h := integral_identity_eq_rel_lattice_system (A ⊔ B).2 B.2 le_sup_right
  have h' := integral_identity_eq_rel_lattice_system A.2 (A ⊓ B).2 inf_le_left
  rw [Sublattice.coe_sup, N.toMeasuredSubmoduleSystem.rel_identity] at h
  rw [Sublattice.coe_inf, N.rel_inf] at h'
  rw [Sublattice.coe_sup, Sublattice.coe_inf]
  linarith
theorem strict_mono_gt_integral_identity : StrictMono fun A : N.L ι => N.logIndex A.1 := fun A B h => by
  have := ENNReal.toReal_pos (fun e => h.not_ge (N.strict e)) (rel_distinct_lattice_system B.2 A.2)
  rwa [← integral_identity_eq_rel_lattice_system B.2 A.2 h.le, sub_pos] at this
theorem tendsto_bound_lattice_system (a : ℕ → N.L ι) (h : Monotone a) (hb : BddAbove (Set.range fun n => N.logIndex (a n).1)) :
    ∃ b : N.L ι, (∀ n, a n ≤ b) ∧ Tendsto (fun n => N.logIndex (a n).1) atTop (𝓝 (N.logIndex b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, h₀, hB⟩ := N.complete.up (fun n => (a n).1) h <|
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C - N.logIndex (a 0).1)) <| iSup_le fun n => by
      rw [rel_eq_enn_real_lattice_systems_and_degrees (a n).2 (a 0).2 (h n.zero_le)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hC ⟨n, rfl⟩) _)
  have mem : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa only [h₀, zero_add] using hB)
  refine ⟨⟨B, mem⟩, fun n => N.strict (h₀ n), ?_⟩
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB).const_sub (N.logIndex B)
  rw [ENNReal.toReal_zero, sub_zero] at lim
  refine lim.congr fun n => ?_
  rw [Function.comp_apply, ← integral_identity_eq_rel_lattice_system mem (a n).2 (N.strict (h₀ n)), sub_sub_cancel]
theorem tendsto_bound_antitone (a : ℕ → N.L ι) (h : Antitone a) (hb : BddBelow (Set.range fun n => N.logIndex (a n).1)) :
    ∃ b : N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.logIndex (a n).1) atTop (𝓝 (N.logIndex b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, h₀, hB⟩ := N.complete.down (fun n => (a n).1) h <|
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := N.logIndex (a 0).1 - C)) <| iSup_le fun n => by
      rw [rel_eq_enn_real_lattice_systems_and_degrees (a 0).2 (a n).2 (h n.zero_le)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hC ⟨n, rfl⟩) _)
  have mem : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa only [h₀, add_zero] using hB)
  refine ⟨⟨B, mem⟩, fun n => N.strict (h₀ n), ?_⟩
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB).const_add (N.logIndex B)
  rw [ENNReal.toReal_zero, add_zero] at lim
  refine lim.congr fun n => ?_
  rw [Function.comp_apply, ← integral_identity_eq_rel_lattice_system (a n).2 mem (N.strict (h₀ n)), add_sub_cancel]
theorem integral_identity_identity_l2_point (s : ℝ) (A : N.L ι) : N.logIndex (N.shift s ι A).1 = N.logIndex A.1 + s * Fintype.card ι := by
  rcases le_total 0 s with hs | hs
  · exact integral_identity_identity_lattice_system hs A
  · have h := integral_identity_identity_lattice_system (neg_nonneg.2 hs) (N.shift s ι A)
    rw [← N.shift_add, neg_add_cancel, shift_eq_a] at h
    linarith
theorem integral_identity_eq_zero : N.logIndex (N.o.pow ι) = 0 := sub_self _
instance : ShiftLattice (N.L ι) where
  val A := N.logIndex A.1
  val_sup_add_val_inf := add_identity_lattice_system
  strict := N.strict_mono_gt_integral_identity ι
  up := N.tendsto_bound_lattice_system ι
  down := N.tendsto_bound_antitone ι
  rank := Fintype.card ι
  shift s := N.shift s ι
  shift_add s t := N.shift_add s t ι
  val_shift := N.integral_identity_identity_l2_point ι
  base := ⟨_, N.pow_mem ι⟩
  val_base := N.integral_identity_eq_zero ι
  base_le_shift s hs := (N.pow_le_shift_and_rel_eq s ι hs).1
abbrev X := L2Point (N.L Unit)
section Laws
variable {N ι} {κ : Type} [Fintype κ]
theorem rel_distinct (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := rel_distinct_lattice_system A.2 B.2
theorem rel_eq_enn_real_lattice_system (A B : N.L ι) : N.rel A.1 B.1 = ENNReal.ofReal (RealValuedLattice.rel A B) := by
  rw [← N.rel_inf]
  exact rel_eq_enn_real_lattice_systems_and_degrees A.2 (A ⊓ B).2 inf_le_left
theorem integral_identity_eq_rel (A B : N.L ι) : N.logIndex A.1 - N.logIndex B.1 = (N.rel A.1 B.1).toReal - (N.rel B.1 A.1).toReal :=
  integral_identity_eq_rel_lattice_systems_and_degrees A.2 B.2
private theorem comap_submodule_eq_submodule_system_lattice_system {μ : Type} [Fintype μ] [DecidableEq ι] {j : Matrix ι μ R} {p : Matrix κ ι R}
    {r : Matrix μ ι R} {s : Matrix ι κ R} (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) (X : N.toSubmoduleSystem.Sub ι) :
    (X.comap j).map j = X ⊓ SubmoduleSystem.Sub.comap p ⊥ := by
  refine SubmoduleSystem.Sub.ext fun x => ⟨?_, fun ⟨hx, hp⟩ => ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, SubmoduleSystem.Sub.submodule_system_iff_arithmetic_action.2 (SubmoduleSystem.Sub.sub_iff_s_identity.2 (by rw [arithmetic_action_identity_comm, h₄, arithmetic_action_eq_zero]))⟩
  · have e : arithmeticAction N.W j (arithmeticAction N.W r x) = x := by
      have := arithmetic_action_eq_eval (R := R) x
      rwa [← h₃, arithmetic_action_identity_submodule_system, arithmetic_action_identity, arithmetic_action_identity, SubmoduleSystem.Sub.sub_iff_s_identity.1 (SubmoduleSystem.Sub.submodule_system_iff_arithmetic_action.1 hp), map_zero, add_zero] at this
    exact ⟨arithmeticAction N.W r x, SubmoduleSystem.Sub.submodule_system_iff_arithmetic_action.2 (e.symm ▸ hx), e⟩
theorem integral_identity_eq_deg {μ : Type} [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] (j : Matrix ι μ R)
    (p : Matrix κ ι R) (r : Matrix μ ι R) (s : Matrix ι κ R) (h₁ : r * j = 1) (h₂ : p * s = 1)
    (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) {A : N.toSubmoduleSystem.Sub ι} (hA : A ∈ N.L ι) :
    N.logIndex A = N.logIndex (A.comap j) + N.logIndex (A.map p) := by
  have hj := (N.map_mem' r j h₁).2
  have hp := (N.map_mem' p s h₂).1
  have hRelBoundIdentityLatticeSystem : ∀ X ∈ N.L ι, ∀ D ∈ N.L ι, D ≤ X → N.logIndex X - N.logIndex D =
      N.logIndex (X.map p) - N.logIndex (D.map p) + (N.logIndex (X.comap j) - N.logIndex (D.comap j)) := fun X hX D hD h => by
    rw [integral_identity_eq_rel_lattice_system hX hD h, integral_identity_eq_rel_lattice_system (hp X hX) (hp D hD) (SubmoduleSystem.Sub.mono_identity p h),
      integral_identity_eq_rel_lattice_system (hj X hX) (hj D hD) (SubmoduleSystem.Sub.monotone_setoid j h),
      ← ENNReal.toReal_add (rel_distinct_lattice_system (hp X hX) (hp D hD)) (rel_distinct_lattice_system (hj X hX) (hj D hD)),
      ← N.toMeasuredSubmoduleSystem.rel_map_comap j, comap_submodule_eq_submodule_system_lattice_system h₃ h₄, ← N.toMeasuredSubmoduleSystem.rel_identity_enn_real p h]
  have hD := (N.L ι).inf_mem hA (N.pow_mem ι)
  have e := hRelBoundIdentityLatticeSystem A hA _ hD inf_le_left
  have e' := hRelBoundIdentityLatticeSystem _ (N.pow_mem ι) _ hD inf_le_right
  rw [SubmoduleSystem.Sub.pow_eq_obj h₂, SubmoduleSystem.Sub.comap_submodule_identity_rel_bound h₁, integral_identity_eq_zero, integral_identity_eq_zero, integral_identity_eq_zero] at e'
  linarith
omit [Fintype ι] in
private theorem sel_eq_one [DecidableEq ι] (e : κ ≃ ι) : selImpl R e.symm * selImpl R e = 1 := by
  rw [sel_identity, e.self_comp_symm, one_identity_matrix_action_and_direct_sum]
private theorem comap_submodule_membership_lattice_system (e : κ ≃ ι) {X : N.toSubmoduleSystem.Sub κ} (hX : X ∈ N.L κ) : X.comap (selImpl R e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (sel_eq_one e)).2 X hX
private theorem shift_identity_lattice_systems_and_degrees (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, comap_submodule_membership_lattice_system e X.2⟩).1 = (N.shift s κ X).1.comap (selImpl R e) := by
  classical
  exact (N.shift_map_and_comap s _ _ (sel_eq_one e) X).2
private def toFunElimLatticeSystem (ι J : Type) : (ι × J) ⊕ ι ≃ ι × Option J where
  toFun := Sum.elim (fun p => (p.1, some p.2)) fun i => (i, none)
  invFun p := p.2.elim (.inr p.1) fun j => .inl (p.1, j)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨_, _ | _⟩ <;> rfl
theorem comap_membership {J : Type} [Fintype J] {A : J → N.toSubmoduleSystem.Sub ι} (h : ∀ j, A j ∈ N.L ι) :
    SubmoduleSystem.Sub.pi A ∈ N.L (ι × J) := by
  revert A
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ {A : J → N.toSubmoduleSystem.Sub ι}, (∀ j, A j ∈ N.L ι) → SubmoduleSystem.Sub.pi A ∈ N.L (ι × J)) ?_ ?_ ?_ J
  · intro α β _ e ih A h
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    convert comap_submodule_membership_lattice_system ((Equiv.refl ι).prodCongr e) (ih fun a => h (e a)) using 1
    refine SubmoduleSystem.Sub.ext fun x => ?_
    rw [SubmoduleSystem.Sub.comap_submodule_iff_order_on_submodules, SubmoduleSystem.Sub.submodule_system_iff, SubmoduleSystem.Sub.submodule_system_iff]
    exact e.surjective.forall
  · intro A _
    rw [SubmoduleSystem.Sub.s_identity_lattice_systems_and_degrees (SubmoduleSystem.Sub.pi A) (N.o.pow _)]
    exact N.pow_mem _
  · intro α _ ih A h
    convert comap_submodule_membership_lattice_system (toFunElimLatticeSystem ι α) (N.directSum_mem _ (ih fun a => h (some a)) _ (h none)) using 1
    refine SubmoduleSystem.Sub.ext fun x => ?_
    rw [SubmoduleSystem.Sub.comap_submodule_iff_order_on_submodules, SubmoduleSystem.Sub.direct_sum_submodules_iff_inl, SubmoduleSystem.Sub.submodule_system_iff, SubmoduleSystem.Sub.submodule_system_iff, Option.forall, and_comm]
    rfl
private theorem comap_submodule_identity_lattice_system (e : κ ≃ ι) (U : N.toSubmoduleSystem.Sub Unit) : (U.pow κ).comap (selImpl R e) = U.pow ι := by
  classical
  exact SubmoduleSystem.Sub.comap_submodule_identity_rel_bound (sel_eq_one e) U
private theorem shift_identity_lattice_system (A : N.L Unit) : ∃ h : A.1.pow ι ∈ N.L ι,
    ∀ s, (N.shift s ι ⟨A.1.pow ι, h⟩).1 = (N.shift s Unit A).1.pow ι := by
  have equiv : ∀ {α β : Type} [Fintype α] [Fintype β] (_ : α ≃ β),
      (∃ h : A.1.pow α ∈ N.L α, ∀ s, (N.shift s α ⟨A.1.pow α, h⟩).1 = (N.shift s Unit A).1.pow α) →
      ∃ h : A.1.pow β ∈ N.L β, ∀ s, (N.shift s β ⟨A.1.pow β, h⟩).1 = (N.shift s Unit A).1.pow β := by
    rintro α β _ _ e ⟨h, hs⟩
    refine ⟨comap_submodule_identity_lattice_system e A.1 ▸ comap_submodule_membership_lattice_system e h, fun s => ?_⟩
    have := shift_identity_lattice_systems_and_degrees s e ⟨_, h⟩
    simpa only [hs, comap_submodule_identity_lattice_system] using this
  refine Fintype.induction_empty_option (P := fun ι _ => ∃ h : A.1.pow ι ∈ N.L ι,
    ∀ s, (N.shift s ι ⟨A.1.pow ι, h⟩).1 = (N.shift s Unit A).1.pow ι) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact equiv e ih
  · refine ⟨?_, fun s => SubmoduleSystem.Sub.s_identity_lattice_systems_and_degrees _ _⟩
    rw [SubmoduleSystem.Sub.s_identity_lattice_systems_and_degrees (A.1.pow _) (N.o.pow _)]
    exact N.pow_mem _
  · rintro α _ ⟨h, hs⟩
    refine equiv (Equiv.optionEquivSumPUnit.{0} α).symm ?_
    have e : ∀ U : N.toSubmoduleSystem.Sub Unit, U.pow (α ⊕ Unit) = (U.pow α).directSum U := fun U => by
      rw [SubmoduleSystem.Sub.direct_sum_submodules_identity_rel_bound, SubmoduleSystem.Sub.n_identity]
    refine ⟨e A.1 ▸ N.directSum_mem _ h _ A.2, fun s => ?_⟩
    have := N.shift_directSum s ⟨_, h⟩ A
    simpa only [hs, e] using this
theorem comap_linear_map {A : N.toSubmoduleSystem.Sub Unit} (h : A ∈ N.L Unit) : A.pow ι ∈ N.L ι := (shift_identity_lattice_system ⟨A, h⟩).1
end Laws
end LatticeSystem

end ArithmeticProofFramework
