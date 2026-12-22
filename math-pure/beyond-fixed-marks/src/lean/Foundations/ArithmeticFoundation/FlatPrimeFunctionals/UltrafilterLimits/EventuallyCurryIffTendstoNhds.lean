-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.ExistsMatrixDep
public import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset BinaryIndex} {j : ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem injective_gt_inl_lab (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) :
    Function.Injective fun u : ρ × κ × UniformDyadicSample I j => inlLab s I E j u.1 u.2.1 u.2.2 := by
  rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrFun h (.inl false))
  obtain ⟨h3, -⟩ := Prod.ext_iff.1 (congrFun h (.inl true))
  rw [show i = i' from Sum.inl.inj h1, show ω = ω' from UniformDyadicSample.injective_cm_field_properties h2, show r = r' from Sum.inr.inj h3]

def cMFieldPropertiesInlLab (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) : InjInjectiveCatData (MoveCarrier E) where
  U := ρ × κ × UniformDyadicSample I j
  X := MoveCarrierLocal ρ κ I j
  c u := s.v u.1 u.2.1
  l u := inlLab s I E j u.1 u.2.1 u.2.2
  inj := injective_gt_inl_lab s I E j

theorem inl_eq_s_sup (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (s : FilteredColumnSystem BinaryIndex ρ κ) :
    (cMFieldPropertiesInlLab s I E j).val φ (.inl false) (inlLocal s I E j (.inl false)) = φ.sSupGNonnegSSup (tendstoGtElimDistinct s I E j) (inlLocal s I E j) := by
  have h1 : (cMFieldPropertiesInlLab s I E j).evalEqSum = tendstoGtElimDistinct s I E j := funext fun z => by
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun r _ => (Fintype.sum_prod_type _).trans ?_)
    exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ => hq_eq Iff.rfl
  refine congrArg₂ φ.sSupGNonnegSSup h1 (funext₂ fun p a => ?_)
  rcases p with (_ | _) | _ <;> simp [inlLocal]

def inlEventuallyCurryIffTendstoNhds (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (v : Matrix ρ κ ℤ) (s' : FilteredColumnSystem BinaryIndex ρ' κ') (I : Finset BinaryIndex) (j : ℕ)
    (h : (∃ r i, v r i ≠ 0) ∨ ∃ u, (cMFieldPropertiesInlLab s' I E j).c u ≠ 0) : RealDepData ρ κ E :=
  ⟨φ, v, cMFieldPropertiesInlLab s' I E j, inlLocal s' I E j (.inl false), h⟩

theorem s_sup_eq_inl (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (s : FilteredColumnSystem BinaryIndex ρ κ) (s' : FilteredColumnSystem BinaryIndex ρ' κ') (hj : #I ≤ j)
    (h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (cMFieldPropertiesInlLab s' I E j).c u ≠ 0) :
    φ.sSupGNonnegSSup (tendstoGtElimDistinct (s.directSum s') I E j) (inlLocal (s.directSum s') I E j) =
      (inlEventuallyCurryIffTendstoNhds φ s.v s' I j h).matrixDepReflCat (cMFieldPropertiesPartitionProductsAndShiftBounds s.x I E j) fun i => s.β i - ioiLogUniv (s.x i) I j := by
  have := UniformDyadicSample.nonempty_of_is_pushforward hj
  rw [← inl_eq_s_sup]
  refine (InjInjectiveCatData.injective_inj_eq (N := cMFieldPropertiesInlLab (s.directSum s') I E j) (N' := (inlEventuallyCurryIffTendstoNhds φ s.v s' I j h).inlGt (cMFieldPropertiesPartitionProductsAndShiftBounds s.x I E j))
    φ _ (Sum.elim (fun u => (.inl u.1, .inl u.2.1, u.2.2)) fun u => (.inr u.1, .inr u.2.1, u.2.2))
    ?_ ?_ ?_ (RealDepData.inl_gt_ne_zero_refl_cat ..) ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨.inl (r, i, ω), rfl⟩ hu
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact absurd ⟨.inr (r, i, ω), rfl⟩ hu
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) (⟨r', i', ω'⟩ | ⟨r', i', ω'⟩) p
    · refine Prod.ext_iff.trans (Iff.trans ?_ (RealDepData.encode_bound_iff_comap_distinct ..).symm)
      rcases p with (_ | _) | a
      · exact and_congr (by simp [cMFieldPropertiesInlLab, inlLab, comapDistinct]) UniformDyadicSample.injective_cm_field_properties.eq_iff
      · exact and_congr (by simp [cMFieldPropertiesInlLab, inlLab, comapDistinct]) UniformDyadicSample.injective_cm_field_properties.eq_iff
      · refine (and_congr_right fun hi => ?_).trans (and_congr_left' (by simp [cMFieldPropertiesInlLab, inlLab, comapDistinct]))
        obtain rfl : i = i' := Sum.inl.inj (Sum.inl.inj hi)
        rfl
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine Iff.trans ?_ Sum.inr_injective.eq_iff.symm
      rcases p with (_ | _) | a <;> simp [inlEventuallyCurryIffTendstoNhds, cMFieldPropertiesInlLab, inlLab, FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular]
  · rintro (_ | _) <;> rfl

theorem tendsto_gt_lam_eventually_curry_iff_tendsto_nhds (K K' : ℝ) :
    Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ) * (2 / 2 ^ p.2) + K * (derivMemW p.2 * (p.2 + 1)) + K' / p.1) filterFlatEvaluations (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ => (2 / 2 ^ j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h2 : Tendsto (fun j : ℕ => derivMemW j * (j + 1)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ 2 / 2 ^ (j + 1) * 4) atTop (𝓝 (0 * 4)) :=
      ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp (tendsto_add_atTop_nat 1)).mul_const 4
    have h4 := h3.sqrt
    rw [zero_mul, Real.sqrt_zero] at h4
    refine h4.congr fun j => ?_
    rw [derivMemW, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ j + 1), ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  refine Metric.tendsto_nhds.2 fun ε hε => eventually_curry_iff.2 ?_
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_const_div_atTop_nhds_zero_nat K') (ε / 2) (half_pos hε)] with L hL
  have h5 := (h1.const_mul (L : ℝ)).add (h2.const_mul K)
  rw [mul_zero, mul_zero, add_zero] at h5
  refine ((Metric.tendsto_nhds.1 h5 (ε / 2) (half_pos hε)).mono fun j hj => ?_).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  rw [dist_zero_right] at hL hj ⊢
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem value_pos_eventually_curry_iff_tendsto_nhds (j₀ : ℕ) : ∀ᶠ p in filterFlatEvaluations, 0 < p.1 ∧ j₀ ≤ p.2 := by
  refine eventually_curry_iff.2 ((eventually_gt_atTop 0).mono fun L hL => ?_)
  exact ((eventually_ge_atTop j₀).mono fun j hj => ⟨hL, hj⟩).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)

end ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
