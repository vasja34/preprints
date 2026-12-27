module

public import FourChannels.Invisible
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section
noncomputable section

namespace FourChannels
open Matrix Kind
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem small_perturbation {W : Type} [Fintype W] [DecidableEq W] (A : Matrix W W ℂ)
    (h : A.IsHermitian) (c t : ℝ) (ht : 0 < t) (he : t < c/(‖A‖+1)) :
    (c • (1 : Matrix W W ℂ) + t • A).PosSemidef := by
  have v := IsSelfAdjoint.le_algebraMap_norm_self (-A) h.isSelfAdjoint.neg
  rw [norm_neg,Algebra.algebraMap_eq_smul_one,neg_le_iff_add_nonneg'] at v
  have hm : 0 ≤ c - t*‖A‖ := by
    rw [lt_div_iff₀ (by positivity)] at he
    linarith
  have e : c • (1 : Matrix W W ℂ) + t • A =
      (c-t*‖A‖) • (1 : Matrix W W ℂ) + t • (A + ‖A‖ • 1) := by
    rw [sub_smul,smul_add,smul_smul]
    abel
  rw [e]
  exact (PosSemidef.one.smul hm).add (v.posSemidef.smul ht.le)

variable {D : Type} [Fintype D] [LinearOrder D]

def drift (v : Quad D → ℝ) (t : ℝ) : Table D :=
  fun x => standard D mixed x + (t : ℂ) * (v x : ℂ)

theorem drift_injective {v : Quad D → ℝ} (h : v ≠ 0) : Function.Injective (drift v) := by
  intro s t he
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  have e := add_left_cancel (show standard D mixed x + (s : ℂ) * (v x : ℂ) =
      _ + (t : ℂ) * (v x : ℂ) from congrFun he x)
  have hv : (v x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  exact Complex.ofReal_injective (mul_right_cancel₀ hv e)

theorem drift_channel [Nonempty D] {v : Quad D → ℝ} (hs : ∀ x, v x.rev = v x)
    (hp : ∀ i j, ∑ a, v ⟨a,a,i,j⟩ = 0) {t : ℝ}
    (h : t ∈ Set.Ioo 0 ((Fintype.card D : ℝ)⁻¹ / (‖choi (fun x => (v x : ℂ))‖ + 1))) :
    Channel (drift v t) := by
  let A := choi (fun x => (v x : ℂ))
  have ha : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    rintro ⟨i,a⟩ ⟨j,b⟩
    have k : v ⟨b,a,j,i⟩ = v ⟨a,b,i,j⟩ := hs ⟨a,b,i,j⟩
    simp [A,choi,k]
  constructor
  · have e : choi (drift v t) =
        (Fintype.card D : ℝ)⁻¹ • (1 : Matrix (D × D) (D × D) ℂ) + t • A := by
      ext ⟨i,a⟩ ⟨j,b⟩ : 1
      simp [A,choi,drift,standard,Matrix.one_apply,Complex.real_smul,and_comm]
    rw [e]
    exact small_perturbation A ha _ _ h.1 h.2
  · intro i j
    simp only [drift,Finset.sum_add_distrib,← Finset.mul_sum,
      ← Complex.ofReal_sum,hp,Complex.ofReal_zero,mul_zero,add_zero]
    exact (standard_channel mixed).trace i j

/-- No finite family can exhaust the feasible completions of an undersized answer set. -/
theorem ambiguity [Nonempty D] (Q : Finset (Quad D))
    (hn : 2*Q.card + Fintype.card D < Fintype.card D ^ 4)
    (F : Set (Table D)) (hf : F.Finite) :
    ∃ T, Channel T ∧ T ∉ F ∧ Observes Q T (standard D mixed) := by
  obtain ⟨v,hv,hs,hp,hq⟩ := invisible Q hn
  let b := (Fintype.card D : ℝ)⁻¹ / (‖choi (fun x => (v x : ℂ))‖ + 1)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨t,ht,hm⟩ := (Set.Ioo_infinite hb).exists_notMem_finite
    (hf.preimage (drift_injective hv).injOn)
  refine ⟨drift v t,drift_channel hs hp ht,hm,fun x hx => ?_⟩
  simp [drift,hq x hx]

theorem lower_entries [Nonempty D] (Q : Finset (Quad D))
    (hn : 2*Q.card + Fintype.card D < Fintype.card D ^ 4) :
    ∃ T, Channel T ∧ ¬Listed T ∧ Observes Q T (standard D mixed) := by
  obtain ⟨T,h,hf,hq⟩ := ambiguity Q hn _ (Set.finite_range (standard D))
  exact ⟨T,h,fun ⟨e,he⟩ => hf ⟨e,he.symm⟩,hq⟩

end FourChannels
