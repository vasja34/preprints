module

public import CubicLifts.Quadratic

/-! Extending the translated local model to the entire ring only adds
uniform blocks. This gives one common Gauss factor at all depths. -/
@[expose] public section
namespace CubicLifts
open Finset
noncomputable section
variable {p k : ℕ} [Fact p.Prime] {a : ZMod p × ZMod p}

theorem count_transform (u : (Level p k)ˣ) (t : Level p k) :
    amplitude (fun s => (squareCount ((u : Level p k)*(s-t)) : ℤ)) =
      quadratic (↑u⁻¹ : Level p k) * ZMod.stdAddChar t := by
  let f : Level p k → Level p k := fun x => (↑u⁻¹ : Level p k)*x^2 + t
  symm
  rw [quadratic,sum_mul]
  simp_rw [← AddChar.map_add_eq_mul]
  rw [← sum_fiberwise (univ : Finset (Level p k)) f]
  unfold amplitude
  apply sum_congr rfl
  intro s _
  have e : ∀ x, f x = s ↔ x^2 = (u : Level p k)*(s-t) := by
    intro x
    rw [show f x = (↑u⁻¹ : Level p k)*x^2 + t from rfl,← eq_sub_iff_add_eq]
    conv => lhs; rw [← (u.isUnit.mul_right_inj (b := (↑u⁻¹ : Level p k)*x^2) (c := s-t)),← mul_assoc,
      Units.mul_inv,one_mul]
  have hh : ∑ x ∈ univ.filter (fun x => f x = s), ZMod.stdAddChar (f x) =
      ∑ _ ∈ univ.filter (fun x => f x = s), ZMod.stdAddChar s := by
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2]
  change (∑ x ∈ univ.filter (fun x => f x = s), ZMod.stdAddChar (f x)) = _
  rw [hh]
  simp [e,squareCount,nsmul_eq_mul]

theorem Mark.full_phase (U : Mark k a) :
    ∃ u : (Level p k)ˣ, ∀ c : Lifts k a,
      U.contribution c = quadratic (↑u⁻¹ : Level p k)*ZMod.stdAddChar (U.height c).val := by
  obtain ⟨w,hw,h⟩ := U.normal_profile
  obtain ⟨u,rfl⟩ := (level_map p k).unit hw
  refine ⟨u,fun c => ?_⟩
  rw [← count_transform,contribution,wave,← sub_eq_zero,← amplitude_sub]
  apply invariant_vanishes (stride_ne p k)
  intro t
  have e : reduce p k (t+stride p k) = reduce p k t := by simp
  simp only [Pi.sub_apply]
  by_cases ht : reduce p k t = U.base
  · rw [h c _ (e.trans ht),h c _ ht,sub_self,sub_self]
  have empty (s) (hs : reduce p k s ≠ U.base) : part (reduce p k) c.val U.d s U.P = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun _ hx => hs (part_reduces hx).2.symm)
  have hn : lower p k (t-(U.height c).val) ≠ 0 := by
    intro he
    obtain ⟨z,hz⟩ := stride_range he
    have h0 := congrArg (reduce p k) hz
    rw [map_sub,map_mul,reduce_stride,zero_mul,(U.height c).property] at h0
    exact ht (sub_eq_zero.mp h0)
  rw [empty _ (e ▸ ht),empty _ ht,off_block_square U.hp (↑u) hn
      (show lower p k (t+stride p k-(U.height c).val) = lower p k (t-(U.height c).val) by simp)]

theorem Mark.signed_phase (U : Mark k a) :
    ∃ s : ℂ, s^2 = 1 ∧ ∀ c : Lifts k a,
      U.contribution c = quadratic (1 : Level p k)*(s*ZMod.stdAddChar (U.height c).val) := by
  obtain ⟨u,h⟩ := U.full_phase
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (quadratic_sq U.hp _ u⁻¹.isUnit) with he|he
  · exact ⟨1,one_pow _,fun c => by rw [h,he,one_mul]⟩
  · exact ⟨-1,by norm_num,fun c => by rw [h,he]; ring⟩

theorem PairOnly.phases {U V : Mark k a} (h : PairOnly U V) :
    ∃ s t : ℂ, s^2 = 1 ∧ t^2 = 1 ∧ ∀ c : Lifts k a,
      harmonic c.val U.d = quadratic (1 : Level p k)*
        (s*ZMod.stdAddChar (U.height c).val + t*ZMod.stdAddChar (V.height c).val) := by
  obtain ⟨s,hs,es⟩ := U.signed_phase
  obtain ⟨t,ht,et⟩ := V.signed_phase
  exact ⟨s,t,hs,ht,fun c => by rw [h.split,es,et,mul_add]⟩

end
end CubicLifts
