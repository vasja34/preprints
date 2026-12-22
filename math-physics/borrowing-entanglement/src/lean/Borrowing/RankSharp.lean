module

public import Borrowing.DirectSum
public import Borrowing.Events

@[expose] public section

/-! Exact worst-case values in the abstract measured-lattice comparison. -/
noncomputable section
namespace Borrowing
open Real MeasureTheory ProbabilityTheory Finset

variable {ι : Type*} [Fintype ι] (σ : Type*) [Fintype σ] {n : ℕ}
  (q : ι → ℕ) [∀ j, NeZero (q j)] (w : Catalyst n)

abbrev EventLists (n : ℕ) (q : ι → ℕ) := Events (Layers n q)

def stepDimension (n : ℕ) (q : ι → ℕ) : Dimension (EventLists n q) :=
  eventDimension (stdGaussian (Layers n q))

def attainableRank (a : σ → ι → ℝ) : Set ℝ :=
  let δ := stepDimension n q
  let ε := totalDimension δ σ
  {d | ∃ (U V : σ → EventLists n q) (t : σ → ℝ) (v : σ → EventLists n q → σ → EventLists n q),
    Presented δ U V q w a t ∧ ColumnMaps δ ε v ∧ d = |imageRank ε v U - imageRank ε v V|}

theorem rank_angular_maximum {a : σ → ι → ℝ} (ha : ∀ i j, 0 ≤ a i j) :
    IsGreatest (attainableRank σ q w a) (∑ i, arccos (correlation q w (a i))/(2*π)) := by
  classical
  constructor
  · let U := fun i => stepEvent (before q w (a i)) 0
    let V := fun i => stepEvent (after q w (a i)) 0
    let δ := stepDimension n q
    refine ⟨U,V,fun _ => 0,maskColumn U,event_presentation q w a _,mask_columns δ U,?_⟩
    change _ = |imageRank (totalDimension δ σ) (maskColumn U) U -
      imageRank (totalDimension δ σ) (maskColumn U) V|
    rw [mask_total,mask_total,← sum_sub_distrib]
    have he : ∀ i, δ.size (U i ⊓ U i) - δ.size (V i ⊓ U i) =
        arccos (correlation q w (a i))/(2*π) := by
      intro i
      rw [inf_idem,inf_comm]
      exact event_loss q w (ha i)
    simp_rw [he]
    exact (abs_of_nonneg (sum_nonneg fun i _ =>
      div_nonneg (arccos_nonneg _) (by positivity))).symm
  · rintro _ ⟨U,V,t,v,hp,hv,rfl⟩
    exact rank_by_column hv (presented_loss ha hp)

variable [Nonempty ι]

theorem rank_exact_test :
    IsGreatest {d | ∃ a : σ → ι → ℝ, (∀ i j, 0 ≤ a i j) ∧ d ∈ attainableRank σ q w a}
      (certificate (Fintype.card σ) (groupDistance q w)) := by
  classical
  constructor
  · obtain ⟨k,_,hk⟩ := exists_mem_eq_sup' (s:=univ) univ_nonempty (fun j => copiesCost w (q j))
    let a := fun (_ : σ) (j : ι) => if j = k then (1:ℝ) else 0
    have ha : ∀ i j, 0 ≤ a i j := fun _ _ => by unfold a; split <;> norm_num
    have he : ∀ i, correlation q w (a i) = 1 - groupDistance q w ^ 2 / 2 := by
      intro i
      simp [correlation,a,lossSum,groupDistance,hk]
    refine ⟨a,ha,?_⟩
    have hm := (rank_angular_maximum σ q w ha).1
    simp_rw [he,chord_angle (group_range q w).1 (group_range q w).2] at hm
    rw [sum_const,card_univ,nsmul_eq_mul] at hm
    convert hm using 1
    unfold certificate
    ring
  · rintro _ ⟨a,ha,U,V,t,v,hp,hv,rfl⟩
    exact rank_certificate hv ha hp

end Borrowing
