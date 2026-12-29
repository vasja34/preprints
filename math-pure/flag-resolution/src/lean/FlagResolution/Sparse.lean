module

public import FlagResolution.Clearance

/-! # Local triple sums and the countable closure criterion -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open Set MeasureTheory

def totals (s : Set ℝ) :=
  (fun t : ℝ × ℝ × ℝ => -(t.1+t.2.1+t.2.2)) '' (s ×ˢ s ×ˢ s)

def localSet (S : Set ℝ) (r : ℝ) := closure S ∩ Icc (-r) r

theorem clearance {r : ℝ} {S : Set ℝ} (h : r ∉ totals (localSet S r)) :
    ∃ j, safe S r j := by
  have c : IsCompact (localSet S r) := isCompact_Icc.inter_left isClosed_closure
  have k : IsClosed (totals (localSet S r)) :=
    ((c.prod (c.prod c)).image (by fun_prop)).isClosed
  obtain ⟨δ,hd,e⟩ := Metric.isOpen_iff.mp k.isOpen_compl r h
  obtain ⟨j,g⟩ := exists_nat_gt (2*r/δ)
  refine ⟨j,fun a ha b hb t ht => ?_⟩
  have l {u : ℝ} (hu : u ∈ S) (b : |u| < r) : u ∈ localSet S r :=
    ⟨subset_closure hu,abs_le.mp b.le⟩
  by_cases x : r ≤ |a|
  · exact Or.inl x
  by_cases y : r ≤ |b|
  · exact Or.inr (Or.inl y)
  by_cases z : r ≤ |t|
  · exact Or.inr (Or.inr (Or.inl z))
  have s : δ ≤ |-(a+b+t)-r| := by
    by_contra! f
    exact e (show -(a+b+t) ∈ Metric.ball r δ by rwa [Metric.mem_ball,Real.dist_eq])
      ⟨(a,b,t),⟨l ha (lt_of_not_ge x),l hb (lt_of_not_ge y),l ht (lt_of_not_ge z)⟩,rfl⟩
  refine Or.inr (Or.inr (Or.inr ?_))
  have u : (j:ℝ) ≤ resolution j := by exact_mod_cast (by unfold resolution; omega : j ≤ resolution j)
  exact ((div_lt_iff₀ hd).mp g).le.trans (mul_le_mul u s hd.le (Nat.cast_nonneg _))

theorem totals_small {S : Set ℝ} (c : S.Countable) : (totals S).Countable :=
  (c.prod (c.prod c)).image _

theorem sparse {S : Set ℝ} (c : (closure S).Countable) :
    ∀ᵐ r ∂radial, r ∉ totals (localSet S r) := by
  let : NullSingletonClass radial := ⟨radial_null⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp ((totals_small c).measure_zero radial)]
    with r l t
  obtain ⟨⟨x,y,z⟩,⟨a,b,d⟩,rfl⟩ := t
  exact l ⟨(x,y,z),⟨a.1,b.1,d.1⟩,rfl⟩

theorem lattice_sparse {h : ℝ} (hp : 0 < h) : (closure (grid h)).Countable := by
  have u : grid h = (fun t => t/h) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext x
    simp only [grid,mem_ofPred_eq,mem_preimage,mem_range]
    exact exists_congr fun j => by rw [eq_comm (a := (j:ℝ)),div_eq_iff hp.ne']
  have c : IsClosed (grid h) := u ▸ Int.isClosedEmbedding_coe_real.isClosed_range.preimage
    (continuous_id.div_const h)
  rw [c.closure_eq]
  apply (countable_range (fun z : ℤ => (z:ℝ)*h)).mono
  rintro a ⟨z,e⟩
  exact ⟨z,e.symm⟩

end FlagResolution.Phase
