module

public import BeyondFixedMarks.Recovery

@[expose] public section

/-! Literal images and shifts of the destinations. All the shifts below are integral. -/

noncomputable section
namespace BeyondFixedMarks.Local
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison Filter Topology HeightTest HeightTest.FirstDepth
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
open IntegralRealization Matrix

variable {A : ArithmeticGaussianGeometry} {p : Nat.Primes} {i : Type} [Fintype i]
  {X Y : (place A p).Sub i}

/-- The input submodule of a literal presentation need not be named. -/
def Raw (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (X : (place A p).Sub i) : Prop :=
  ∃ (j : Type) (_ : Fintype j) (t : Matrix i j ℤ) (S : A.M.Sub j),
    (A.realize p S).map t = X

theorem raw_down (z : X ∈ (place A p).C i) (h : Raw A p X) (w : ℕ) :
    Raw A p ((place A p).scale w X) := by
  classical
  obtain ⟨j,_,t,S,rfl⟩ := h
  refine ⟨j, inferInstance, Presentation.timesP (i := i) p w * t, S, ?_⟩
  rw [← Sub.h_identity, Presentation.act A p _ z]

theorem raw_cancel_one (z : X ∈ (place A p).C i) (b : X ≤ (place A p).o.pow i)
    (h : Raw A p ((place A p).scale 1 X)) : Raw A p X := by
  classical
  obtain ⟨j,_,t,S,hS⟩ := h
  let E := S.directSum (⊤ : A.M.Sub i) ⊓ Sub.comap (intMatrixCast ℚ (fromCols t (pI p i))) ⊥
  let V := (A.realize p E).map (sndZ j i)
  have a : V ∈ (place A p).C i :=
    (place A p).map_mem_C _ _ (A.isPure_and_localRank_eq_rank p E).1.1
  have r : V = (place A p).o.pow i ⊓ ((A.realize p S).map t).comap (pI p i) := by
    unfold V E
    rw [A.realize_inf_comap, A.sub_eq_bot, A.realize_directSum, sndZ,
      MatrixDegreeCalculus.snd_direct_sum_inf_ker, ArithmeticGaussianGeometry.realize_top]
  have q : (place A p).scale 1 V = (place A p).scale 1 X := by
    have g := A.map_smul_eq_scale_padicValInt p _ a p.val (Int.natCast_ne_zero.mpr p.2.ne_zero)
    rw [padicValInt.self p.2.one_lt, Nat.cast_one] at g
    rw [← g]
    change Sub.map (pI p i) V = _
    rw [r, map_inf_comap, hS]
    have u := ((monotone_in_proof 1 z h_ss_identity_mem).mpr b)
    have l : ((place A p).o.pow i).map (pI p i) = (place A p).scale 1 ((place A p).o.pow i) := by
      rw [← ArithmeticGaussianGeometry.realize_top (A := A) p, p_i_local]
    rw [l]
    exact inf_eq_right.mpr u
  exact ⟨j ⊕ i, inferInstance, sndZ j i, E, le_antisymm
    ((monotone_in_proof 1 a z).mp q.le) ((monotone_in_proof 1 z a).mp q.ge)⟩

theorem raw_iff (z : X ∈ (place A p).C i) (b : X ≤ (place A p).o.pow i) (w : ℕ) :
    Raw A p ((place A p).scale w X) ↔ Raw A p X := by
  refine ⟨?_,fun h => raw_down z h w⟩
  induction w with
  | zero => rw [Nat.cast_zero, s_identity z]; exact id
  | succ w ih =>
    rw [Nat.cast_succ, add_comm (w : ℝ), ClosedSubmoduleSystem.single_eq_mul _ _ z]
    exact fun h => ih (raw_cancel_one ((place A p).scale_mem_C w X z)
      (((place A p).scale_le _ (Nat.cast_nonneg w) _ z).trans b) h)

theorem scaled_iff (z : X ∈ (place A p).C i) (b : X ≤ (place A p).o.pow i) :
    Presented A p X ↔ ∀ n : ℕ, ∃ w : ℕ, Raw A p ((place A p).scale w (tube A p n X)) := by
  have a (n : ℕ) : tube A p n X ∈ (place A p).C i :=
    (place A p).L_le_C _ (isom_mem _ z)
  have u (n : ℕ) : tube A p n X ≤ (place A p).o.pow i :=
    sup_le b ((place A p).scale_le _ (Nat.cast_nonneg n) _ h_ss_identity_mem)
  constructor
  · exact fun h n => ⟨1, (raw_iff (a n) (u n) 1).mpr (h.2 n)⟩
  · refine fun h => ⟨z, fun n => ?_⟩
    obtain ⟨w,d⟩ := h n
    exact (raw_iff (a n) (u n) w).mp d

end BeyondFixedMarks.Local

