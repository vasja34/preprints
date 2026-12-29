module

public import HiddenDimension.Chart
public import HiddenDimension.Law

@[expose] public section

namespace FlagRanks
open MeasureTheory Module
attribute [local instance] Draw.field Draw.group Draw.space Draw.finite

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
   {run : Ω → Draw}

noncomputable def proportion {w : Draw} (s : Submodule w.K w.V) : ℝ := (rank s : ℝ)/w.dim

/-- The two singles and their intersection are readings of the same law. -/
def Matching (μ : Measure Ω) (run : Ω → Draw)
    (U W : ∀ ω, Submodule (run ω).K (run ω).V) : Prop :=
  Integrable (fun ω => proportion (U ω)) μ ∧
  Integrable (fun ω => proportion (W ω)) μ ∧
  Integrable (fun ω => proportion (U ω ⊓ W ω)) μ ∧
  (∫ ω, proportion (U ω) ∂μ) + (∫ ω, proportion (W ω) ∂μ) = 1 ∧
  (∫ ω, proportion (U ω ⊓ W ω) ∂μ) = 0

theorem complement_ae {U W : ∀ ω, Submodule (run ω).K (run ω).V}
    (h : Matching μ run U W) : ∀ᵐ ω ∂μ, IsCompl (U ω) (W ω) := by
  obtain ⟨u,v,i,s,z⟩ := h
  have low : 0 ≤ (fun ω => proportion (U ω ⊓ W ω)) := by
    intro ω
    exact div_nonneg (by exact_mod_cast rank_ge (U ω ⊓ W ω)) (Nat.cast_nonneg _)
  have zi := (integral_eq_zero_iff_of_nonneg low i).mp z
  have top : 0 ≤ fun ω =>
      1 + proportion (U ω ⊓ W ω) - (proportion (U ω) + proportion (W ω)) := by
    intro ω
    have d : (0:ℝ) < (run ω).dim := by exact_mod_cast (run ω).pos
    have e : ((rank (U ω) : ℝ) + rank (W ω)) - ((run ω).dim : ℝ) ≤
        (rank (U ω ⊓ W ω) : ℝ) := by exact_mod_cast pair_bound (U ω) (W ω)
    change (0:ℝ) ≤ 1 + proportion _ - (proportion _ + proportion _)
    unfold proportion
    rw [← add_div]
    apply sub_nonneg.mpr
    rw [div_le_iff₀ d,add_mul,one_mul,div_mul_cancel₀ _ d.ne']
    linarith
  have ig := ((integrable_const (μ:=μ) (1:ℝ)).add i).sub (u.add v)
  have zd := (integral_eq_zero_iff_of_nonneg top ig).mp (by
    rw [integral_sub (f:=fun ω => 1 + proportion (U ω ⊓ W ω)) (g:=fun ω => proportion (U ω) + proportion (W ω)) ((integrable_const (1:ℝ)).add i) (u.add v),
      integral_add (integrable_const (1:ℝ)) i, integral_add u v, s, z]
    simp)
  filter_upwards [zi,zd] with ω hi hd
  change proportion (U ω ⊓ W ω) = 0 at hi
  change 1 + proportion (U ω ⊓ W ω) - (proportion (U ω) + proportion (W ω)) = 0 at hd
  have d : (0:ℝ) < (run ω).dim := by exact_mod_cast (run ω).pos
  rw [hi,add_zero,sub_eq_zero] at hd
  unfold proportion at hi hd
  rw [← add_div, eq_div_iff d.ne', one_mul] at hd
  have ii : rank (U ω ⊓ W ω) = 0 := by
    exact_mod_cast (div_eq_zero_iff.mp hi).resolve_right d.ne'
  have dd : ((run ω).dim : ℤ) = rank (U ω) + rank (W ω) := by exact_mod_cast hd
  rw [← rank_modular, ii, add_zero] at dd
  refine isCompl_iff.mpr ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp ?_),
      codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  · unfold rank at ii
    exact_mod_cast ii
  · unfold Draw.dim rank at dd
    exact_mod_cast dd.symm

def Inputs (μ : Measure Ω) (run : Ω → Draw) (n : ℕ) : Prop :=
  (∀ ω, Monotone (run ω).A ∧ Monotone (run ω).B ∧ Antitone (run ω).C ∧
    (run ω).A n = ⊤ ∧ (run ω).B n = ⊤ ∧ (run ω).C n = ⊥) ∧
  Matching μ run (fun ω => (run ω).A 0) (fun ω => (run ω).B 0) ∧
  (∀ i : Fin (n+1),
   Matching μ run (fun ω => (run ω).C i) (fun ω => (run ω).A i) ∧
   Matching μ run (fun ω => (run ω).C i) (fun ω => (run ω).B i))

theorem exact_ae {n : ℕ} (h : Inputs μ run n) :
    ∀ᵐ ω ∂μ, Exact n (run ω).A (run ω).B (run ω).C := by
  have l := ae_all_iff.mpr (fun i => complement_ae (h.2.2 i).1)
  have r := ae_all_iff.mpr (fun i => complement_ae (h.2.2 i).2)
  filter_upwards [complement_ae h.2.1,l,r] with ω a b c
  obtain ⟨a₁,a₂,a₃,t⟩ := h.1 ω
  exact ⟨a₁,a₂,a₃,fun i hi => ⟨b ⟨i,by omega⟩, c ⟨i,by omega⟩⟩,a,t⟩

end FlagRanks
