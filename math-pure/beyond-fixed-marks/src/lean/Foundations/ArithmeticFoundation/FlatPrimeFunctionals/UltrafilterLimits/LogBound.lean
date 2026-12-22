-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.EventuallyCurryIffTendstoNhds

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.HsNeIffTheory
open ArbitraryCatTheory
variable {ρ κ ρ' κ' : Type} {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

theorem is_admissible_in_proof_lim_valid [DecidableEq ρ] [DecidableEq ρ'] {Q : PartitionPath BinaryIndex → Prop} {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'}
    (hs : s.IsAdmissible Q) (hs' : s'.IsAdmissible Q) : (s.directSum s').IsAdmissible Q := by
  refine ⟨Sum.rec hs.1 hs'.1, Sum.rec (fun r => ?_) fun r => ?_⟩
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hi]⟩

theorem e_pos_in_proof_log_bound [DecidableEq ρ] [Nonempty ρ] {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)) : ∀ e ∈ E, 0 < e :=
  let ⟨i, _⟩ := hs.2 (Classical.arbitrary ρ)
  (hs.1 i).2.2.1

theorem tendsto_at_top_tag_condition : Tendsto (fun p : ℕ × ℕ => derivMemW p.2) filterFlatEvaluations (𝓝 0) := by
  have h1 : Tendsto derivMemW atTop (𝓝 0) := Real.sqrt_zero ▸
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).sqrt
  exact h1.comp (tendsto_atTop.2 fun j => (value_pos_eventually_curry_iff_tendsto_nhds j).mono fun _ h => h.2)

theorem tendsto_gt_filter : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) filterFlatEvaluations atTop :=
  tendsto_atTop.2 fun a => eventually_curry_iff.2
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop a).mono fun _ h => .of_forall fun _ => h)

theorem a_le_b_log_bound {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f ultrafilterInProof (𝓝 a)) (hg : Tendsto g ultrafilterInProof (𝓝 b))
    (K K' : ℝ) (h : ∀ᶠ p in filterFlatEvaluations, f p ≤ g p + K * derivMemW p.2 + K' / p.1) : a ≤ b := by
  have hU : (ultrafilterInProof : Filter (ℕ × ℕ)) ≤ filterFlatEvaluations := Ultrafilter.of_le _
  have h1 := (hg.add ((tendsto_at_top_tag_condition.mono_left hU).const_mul K)).add
    ((tendsto_const_nhds (x := K')).div_atTop (tendsto_gt_filter.mono_left hU))
  rw [mul_zero, add_zero, add_zero] at h1
  exact le_of_tendsto_of_tendsto hf h1 (h.filter_mono hU)

theorem a_eq_b_log_bound {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f ultrafilterInProof (𝓝 a)) (hg : Tendsto g ultrafilterInProof (𝓝 b))
    (h : ∀ᶠ p in filterFlatEvaluations, f p = g p) : a = b :=
  tendsto_nhds_unique_of_eventuallyEq hf hg (h.filter_mono (Ultrafilter.of_le _))

variable (Φ : FlatVleftIntegralUltrafilterData F I E)

theorem univ_identity_log_bound {p : ℕ × ℕ} (hp : 0 < p.1) : (Φ.Φ p).g univ = (Φ.Φ p).G := by
  have : Nonempty (univ : Finset (MoveCarrier E)) := ⟨⟨.inl false, mem_univ _⟩⟩
  rw [Φ.aevalIdentityIdentityUltrafilterFlat, Φ.singleIdentityUltrafilterFlat p hp, F.vleft_identity, vleft_eq_range, vleft_eq_range]
  congr 1
  exact Set.ext fun _ => ⟨fun ⟨v, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨⟨v, mem_univ v⟩, h⟩⟩

theorem add_bound_log_bound (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, 0 < p.1 → p.1 ≤ (Φ.Φ p).G ∧ (Φ.Φ p).G ≤ p.1 + K * derivMemW p.2 :=
  (flat_bound hE).imp fun _ h p hp => Φ.singleIdentityUltrafilterFlat p hp ▸ h p.2 p.1 p.1.cast_nonneg

theorem mul_bound_in_proof_log_bound (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ p : ℕ × ℕ, (Φ.Φ p).g (algebraMapIdentity E) ≤ K * derivMemW p.2 := by
  obtain ⟨n, e, he⟩ := strict_mono_eq_univ hE
  have : Nonempty (algebraMapIdentity E) := ⟨⟨_, inl_membership_algebra_map_identity⟩⟩
  exact ⟨e (Fin.last n), fun p =>
    ((Φ.aevalIdentityIdentityUltrafilterFlat p _).trans (F.vleft_identity _)).trans_le (vleft_le_mul hE p.2 (he.value_nonneg_labelled_tensor _) he.a_le_last)⟩

private theorem exp_bound_log_bound {G L K b t c : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b) (ht : |t| ≤ K) :
    Real.exp ((t / b + L * (Real.log b + c)) / G) ≤ Real.exp (L * c / G) * (b + t / G + K ^ 2 / (G * L)) := by
  have hG0Impl : 0 < G := hL.trans_le hG
  have hb0Impl : 0 < b := one_pos.trans_le hb
  have hx : |t / b / G| ≤ 1 := by
    rw [abs_div, abs_div, abs_of_pos hb0Impl, abs_of_pos hG0Impl, div_le_one hG0Impl]
    exact (div_le_self (abs_nonneg t) hb).trans (ht.trans (hK.trans hG))
  have h1 : Real.exp (L * Real.log b / G) ≤ b := by
    refine (Real.exp_le_exp.2 ?_).trans_eq (Real.exp_log hb0Impl)
    rw [div_le_iff₀' hG0Impl]
    exact mul_le_mul_of_nonneg_right hG (Real.log_nonneg hb)
  have h2 : b * (t / b / G) ^ 2 ≤ K ^ 2 / (G * L) := by
    have ht2Impl : t ^ 2 ≤ K ^ 2 := sq_abs t ▸ pow_le_pow_left₀ (abs_nonneg t) ht 2
    calc b * (t / b / G) ^ 2 = t ^ 2 / (G * (b * G)) := by field_simp
      _ ≤ K ^ 2 / (G * L) := by
        gcongr
        exact hG.trans (le_mul_of_one_le_left hG0Impl.le hb)
  have h3 : b * Real.exp (t / b / G) ≤ b + t / G + K ^ 2 / (G * L) := by
    have h4 := mul_le_mul_of_nonneg_left (le_of_abs_le (Real.abs_exp_sub_one_sub_id_le hx)) hb0Impl.le
    have h5 : b * (t / b / G) = t / G := by field_simp
    linarith
  calc Real.exp ((t / b + L * (Real.log b + c)) / G)
      = Real.exp (L * c / G) * (Real.exp (L * Real.log b / G) * Real.exp (t / b / G)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h3) (Real.exp_pos _).le

theorem log_bound_ultrafilter_limits {G L K b b' t t' c a : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b) (hb' : 1 ≤ b')
    (ht : |t| ≤ K) (ht' : |t'| ≤ K) (h : Real.exp (a / G) ≤ Real.exp ((t / b + L * (Real.log b + c)) / G) +
      Real.exp ((t' / b' + L * (Real.log b' + c)) / G)) :
    (b + b') * (a - L * (Real.log (b + b') + c)) ≤
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L := by
  have hG0Impl : 0 < G := hL.trans_le hG
  have hB : 0 < b + b' := by linarith
  have h1 := h.trans (add_le_add (exp_bound_log_bound hL hG hK hb ht) (exp_bound_log_bound hL hG hK hb' ht'))
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a / G - L * c / G - Real.log (b + b'))) hB.le
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log hB, mul_div_cancel₀ _ hB.ne'] at h2
  rw [← mul_add, ← div_le_iff₀' (Real.exp_pos _)] at h1
  have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hG0Impl.le
  have e1 : G * ((b + b') * (a / G - L * c / G - Real.log (b + b') + 1)) =
      (b + b') * (a - L * c - G * Real.log (b + b') + G) := by field_simp
  have e2 : G * (b + t / G + K ^ 2 / (G * L) + (b' + t' / G + K ^ 2 / (G * L))) =
      (b + b') * G + t + t' + 2 * K ^ 2 / L := by field_simp; ring
  linarith

end ArithmeticProofFramework.FlatRealization.HsNeIffTheory
