module

public import SmithLayers.DvrMeter

@[expose] public section

noncomputable section
namespace SmithLayers.Local

open IsLocalRing
open scoped Pointwise

variable {R M : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] {π : R} (u : Irreducible π)
  {I J : Type} [Fintype I] [Fintype J]

variable (X Y : Submodule R (I → R))

omit [Fintype I] [IsDiscreteValuationRing R] [IsDomain R] in
theorem up : X ≤ lift π X := fun _ h => X.smul_mem π h

omit [Fintype I] [IsDiscreteValuationRing R] [IsDomain R] in
theorem climbs : Monotone fun n : ℕ => (lift π)^[n] X :=
  monotone_nat_of_le_succ fun n => by rw [Function.iterate_succ_apply']; exact up _

theorem fraction_rank (K : Type) [Field K] [Algebra R K] :
    Module.finrank K (TensorProduct R K X) = Module.finrank R X :=
  Module.finrank_baseChange

include u
theorem rank_lift : Module.finrank R (lift π X) = Module.finrank R X := by
  have b : Module.finrank R (lift π X) = Module.finrank R ↥(π • (lift π X)) :=
    (Submodule.equivMapOfInjective (DistribSMul.toLinearMap R (I → R) π)
      (smul_right_injective _ u.ne_zero) (lift π X)).finrank_eq
  rw [divide] at b
  exact le_antisymm (b.le.trans (Submodule.finrank_mono inf_le_left))
    (Submodule.finrank_mono (up X))

theorem rank_all (n : ℕ) :
    Module.finrank R ((lift π)^[n] X) = Module.finrank R X := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',rank_lift u,ih]

theorem stable_rank (b : lift π X = X) :
    Module.finrank (ResidueField R) (red X) = Module.finrank R X := by
  apply Nat.cast_injective (R:=ℕ∞)
  rw [← layer u,← meet,← divide,b,← pow_one π]
  simpa only [one_mul] using intrinsic u X 1

theorem readings_grow : Monotone ((meter u I).readAt X) :=
  fun _ _ h => (meter u I).ordered (climbs X h)

theorem terminal : ∃ k, ∀ i ≥ k, (meter u I).readAt X i = Module.finrank R X := by
  obtain ⟨k,h⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance
    (⟨_,climbs (π:=π) X⟩ : ℕ →o Submodule R (I → R))
  change ∀ i, k ≤ i → (lift π)^[k] X = (lift π)^[i] X at h
  have a := h (k+1) (Nat.le_succ k)
  rw [Function.iterate_succ_apply'] at a
  refine ⟨k,fun i t => ?_⟩
  change Module.finrank (ResidueField R) (red ((lift π)^[i] X)) = _
  rw [← h i t,stable_rank u _ a.symm,rank_all u]

theorem bounded_rank (i : ℕ) : (meter u I).readAt X i ≤ Module.finrank R X := by
  obtain ⟨k,h⟩ := terminal u X
  exact (readings_grow u X (le_max_left i k)).trans_eq (h _ (le_max_right _ _))

theorem stays {i : ℕ} (e : (meter u I).readAt X i = Module.finrank R X) (j : ℕ) (h : i ≤ j) :
    (meter u I).readAt X j = Module.finrank R X :=
  le_antisymm (bounded_rank u X j) (e.ge.trans (readings_grow u X h))

theorem safe_stop {i : ℕ} (h : Module.finrank R ↥(X ⊔ Y) = Module.finrank R Y)
    (a : (meter u I).readAt (X ⊔ Y) i = Module.finrank R ↥(X ⊔ Y))
    (b : (meter u I).readAt Y i = Module.finrank R Y) (j : ℕ) (c : i ≤ j) :
    (meter u I).gap X Y j = 0 := by
  rw [Meter.gap,stays u _ a _ c,stays u _ b _ c,h,Nat.sub_self]

theorem after (k : ℕ) (h : ∀ j ≥ k, (meter u I).gap X Y j = 0) :
    rel X Y = ↑((meter u I).thick X Y k) := by
  have a := exact_limit u X Y
  rw [a]
  refine le_antisymm (iSup_le fun n => ?_) (le_iSup (fun n => ((meter u I).thick X Y n : ℕ∞)) k)
  rw [Meter.prefix_exact,Meter.prefix_exact]
  apply Nat.cast_le.mpr
  by_cases e : n ≤ k
  · exact Finset.sum_le_sum_of_subset (Finset.range_mono e)
  apply le_of_eq
  symm
  apply Finset.sum_subset (Finset.range_mono (le_of_not_ge e))
  intro i _ b
  exact h i (le_of_not_gt (mt Finset.mem_range.mpr b))

theorem finite_iff :
    rel X Y ≠ ⊤ ↔ Module.finrank R ↥(X ⊔ Y) = Module.finrank R Y := by
  obtain ⟨s,c⟩ := terminal u (X ⊔ Y)
  obtain ⟨t,d⟩ := terminal u Y
  constructor
  · intro f
    rw [exact_limit u] at f
    obtain ⟨k,e⟩ := ENat.exists_eq_iSup_of_lt_top (lt_top_iff_ne_top.mpr f)
    let n := max s (max t k)
    have a : (meter u I).thick X Y (n+1) ≤ (meter u I).thick X Y k := by
      apply (Nat.cast_le (α:=ℕ∞)).mp
      rw [e]
      exact le_iSup (fun m => ((meter u I).thick X Y m : ℕ∞)) (n+1)
    have b : (meter u I).thick X Y k ≤ (meter u I).thick X Y n := by
      rw [Meter.prefix_exact,Meter.prefix_exact]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    have v := a.trans b
    rw [Meter.prefix_exact,Meter.prefix_exact,Finset.sum_range_succ,Meter.gap,c n (le_max_left _ _),
      d n ((le_max_left _ _).trans (le_max_right _ _))] at v
    exact le_antisymm (by omega) (Submodule.finrank_mono le_sup_right)
  intro h
  let k := max s t
  rw [after u X Y k (safe_stop u X Y h (c k (le_max_left _ _)) (d k (le_max_right _ _)))]
  exact WithTop.coe_ne_top

theorem infinite_iff :
    rel X Y = ⊤ ↔ Module.finrank R ↥(X ⊔ Y) ≠ Module.finrank R Y :=
  not_iff_not.mp <| by rw [not_not]; exact finite_iff u X Y

theorem loss_bound (B : Submodule R (I → R)) (s : X ≤ B)
    (b : ∀ i, (meter u I).readAt B i = Module.finrank R B) (n : ℕ) :
    (↑((n+1) * (Module.finrank R B - (meter u I).readAt X n)) : ℕ∞) ≤ rel B X := by
  rw [complete u]
  apply le_iSup_of_le (n+1)
  rw [Nat.cast_le]
  have e := Finset.sum_le_sum (s:=Finset.range (n+1)) fun i hi =>
    Nat.sub_le_sub_left (readings_grow u X (Nat.le_of_lt_succ (Finset.mem_range.mp hi) : i ≤ n))
      (Module.finrank R B)
  simpa only [Meter.gap, sup_eq_left.mpr s,b,Finset.sum_const,Finset.card_range,smul_eq_mul] using e


end SmithLayers.Local
