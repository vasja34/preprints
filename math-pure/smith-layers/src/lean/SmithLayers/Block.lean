module

public import SmithLayers.Repeated

@[expose] public section

noncomputable section
namespace SmithLayers.Measure
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open scoped ENNReal

variable {R : Type} [CommRing R] {I : Type} [Fintype I] [DecidableEq I]
  {M : SubmoduleSystem.{0} R}

def slope (I : Type) [DecidableEq I] (q : R) : Matrix (I ⊕ I) I R :=
  Matrix.fromRows 1 (mulId I q)

def mixed (I : Type) [DecidableEq I] (q : R) :=
  Matrix.fromCols (slope I (0 : R)) (slope I q)

omit [Fintype I] in
theorem slope_cast (R : Type) [CommRing R] (q : ℤ) :
    intMatrixCast R (slope I q) = slope I (q : R) := by
  rw [slope, slope, ← cast_scalar_identity, ← cast_id R]
  ext i j
  cases i <;> rfl

omit [Fintype I] in
theorem mixed_cast (R : Type) [CommRing R] (q : ℤ) :
    intMatrixCast R (mixed I q) = mixed I (q : R) := by
  rw [mixed, cast_cols, slope_cast, slope_cast, Int.cast_zero]
  rfl

theorem slope_pre (P H : M.Sub I) (q : R) :
    (P.directSum H).comap (slope I q) = H.comap (mulId I q) ⊓ P := by
  apply Sub.ext
  intro x
  rw [Sub.submodule_system_iff_arithmetic_action, slope, arithmetic_action_eq_elim,
    arithmetic_action_eq_eval, Sub.direct_sum_submodules_iff_inl, and_comm]
  rfl

theorem horizontal (P : M.Sub I) :
    P.map (slope I (0 : R)) = P.directSum (⊥ : M.Sub I) := by
  apply Sub.ext
  intro x
  rw [Sub.spec_iff_top, Sub.direct_sum_submodules_iff_inl]
  simp only [slope, mulId, zero_smul, arithmetic_action_eq_elim, arithmetic_action_eq_eval,
    arithmetic_action_eq_zero, Sub.coe_bot, Submodule.mem_bot]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hy,rfl⟩
  rintro ⟨hy,hz⟩
  refine ⟨_,hy,?_⟩
  funext j
  cases j with
  | inl i => rfl
  | inr i => exact (congrFun hz i).symm

theorem mixed_size (L : MeasuredSubmoduleSystem.{0} R) (P Q H : L.Sub I) (q : R) :
    L.rel ((P.directSum Q).map (mixed I q)) (H.directSum H) =
      L.rel P H + toll L P Q H q := by
  rw [mixed, map_sum, join_rel, image_rel, image_rel, slope_pre,
    horizontal, ← Sub.direct_sum_submodules_identity_measured_systems, bot_sup_eq,
    slope_pre]
  simp only [mulId, zero_smul, Sub.comap_submodule_eq_top, top_inf_eq, toll]

omit [DecidableEq I] in
theorem sum_floor (D : Data) (p : Nat.Primes) (n : ℕ) :
    floorAt D p (I ⊕ I) n = (floorAt D p I n).directSum (floorAt D p I n) := by
  have e : (D.T p).o.pow (I ⊕ I) = ((D.T p).o.pow I).directSum ((D.T p).o.pow I) := by
    apply Sub.ext
    intro x
    simp only [Sub.aeval_mem_submodule_fix_sub, Sub.direct_sum_submodules_iff_inl]
    exact ⟨fun a => ⟨fun i => a (.inl i),fun i => a (.inr i)⟩,
      fun a => Sum.rec a.1 a.2⟩
  rw [floorAt, e, ClosedSubmoduleSystem.direct_sum_submodules_identity_range_gt_rel _
    ClosedSubmoduleSystem.h_ss_identity_mem ClosedSubmoduleSystem.h_ss_identity_mem]
  rfl

theorem mixed_dimension {K : Type} [Field K] (M : FiniteMassSubmoduleSystem.{0} K)
    (S T : M.Sub I) (q : K) :
    dim M ((S.directSum T).map (mixed I q)) =
      dim M S + toll M.toMeasuredSubmoduleSystem S T ⊥ q := by
  rw [dim, ← Sub.sub_eq_bot_measured_systems, mixed_size]
  rfl

variable {D : Data} (h : Arithmetic D) (p : Nat.Primes)
include h

theorem mixed_at (S T : D.q.M.Sub I) (n : ℕ) (q : ℤ) :
    cost D p n (mixed I q) (S.directSum T) = slot D p S T n q := by
  apply (ENNReal.add_left_inj (cost_finite h p (mixed I q) (S.directSum T) n).2).mp
  rw [balance h, mixed_cast, mixed_dimension, (h.places p).direct, sum_floor,
    mixed_size, above h p, mul_add, add_left_comm (slot _ _ _ _ _ _), slot_balance h p]

theorem mixed_residue (S T : D.q.M.Sub I) (q : ℤ) (nq : q ≠ 0)
    (d : (p.val : ℤ) ∣ q) :
    gap D p (mixed I q) (S.directSum T) =
      dim (D.special p).M (D.red p S ⊓ D.red p T) := by
  apply (ENNReal.add_left_inj (dim_finite (D.special p).M
    ((D.red p (S.directSum T)).map (intMatrixCast _ (mixed I q))))).mp
  rw [gap_balance h, mixed_cast, mixed_dimension,
    toll_field _ _ _ _ (Int.cast_ne_zero.mpr nq), (h.reductions p).direct, mixed_cast,
    (CharP.intCast_eq_zero_iff (AlgebraicClosureZMod p) p.val q).mpr d,
    mixed_dimension, add_comm (dim (D.special p).M (_ ⊓ _)), add_assoc,
    inf_comm (D.red p S), toll_field_zero, reduction_dim h, reduction_dim h]

end SmithLayers.Measure
