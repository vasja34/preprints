-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.ElimExpCondition
public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.ExpLen
public import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.HspanCond
public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.EuclideanSpaceSingle
import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.LogIdentityLogCondition

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace ForAllDataTranscendentalCondition
open DyadicCycleBound GridTensorNetworks

private theorem log_le_polynomial {P : Type} (F : TensorValuation P) {κ : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (y : MvPolynomialMatrix κ → P) {l : ℝ} (hy : ∀ i j, F.d (y (i, true, j)) (y (i, false, j)) = l) :
    2 * κ * (l * Real.log (Fintype.card Q)) ≤ F.val (labelledTensor (evalIdentityCutAndInteriorCoordinates κ Q) y) := by
  have h : MaxCondition (logIdentity (E := Fin 2 × Fin κ) (fun w b => ((w.1, !b, w.2) : MvPolynomialMatrix κ)) fun _ => Q) (evalIdentityCutAndInteriorCoordinates κ Q) :=
    MaxCondition.sub' (fun e z => z (e.1, e.2.2)) fun z => by simp [logIdentity, evalIdentityCutAndInteriorCoordinates]
  refine le_trans (le_of_eq ?_) (F.finrank_bound h.finrank_bound y)
  simp [F.log_identity, hy]

theorem not_pos_hdiam (h : ¬ DyadicCycleLowerBound) : ¬ FlatConditionFlatAndLiouvilleCertificate memConst := by
  rintro ⟨F, hF⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 100 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = 12000 := ⟨_, rfl⟩
  have hκ' : (κ : ℝ) = 100 := by exact_mod_cast hκ
  have hβ' : (β : ℝ) = 12000 := by exact_mod_cast hβ
  obtain ⟨Λ, _, _, pos, hm, hpos, hlen, hdiam, hcoImpl⟩ := load_bound κ
  have hnt : Nontrivial Λ := by
    refine ⟨hm (0, true, ⟨0, by omega⟩), hm (0, false, ⟨0, by omega⟩), fun e => ?_⟩
    have := hlen 0 ⟨0, by omega⟩
    rw [e, dist_self, hκ'] at this
    norm_num at this
  let G := F.toTensorValuation.comapSubmodule pos
  have hG : ∀ p q, G.d p q = dist (pos p) (pos q) := fun p q => by rw [TensorValuation.comap_submodule_identity_tensor_valuation, F.d_eq_dist]
  set c : ℝ := 4 * κ + 8 + G.g (id : Λ → Λ) * Real.log #(univ : Finset Λ).offDiag with hc
  obtain ⟨u, ⟨L, J, hJ0Impl, hJImpl, hEqDyadicCycleSpan, hL⟩, hu, huc⟩ := ((sub_le_rexp h (δ := 1 / 100) (by norm_num) 1100).and
    ((eventually_ge_atTop 300).and (eventually_ge_atTop ⌈10 * c⌉₊))).exists
  replace huc : 10 * c ≤ u := Nat.ceil_le.1 huc
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  obtain ⟨H, expDyadicCycleSpan, hH⟩ := log_identity_identity hJ0Impl L hEqDyadicCycleSpan
  have l2_impl := Real.log_two_gt_d9
  have hOutIdentity := Real.log_two_lt_d9
  have hle := OffDiagOneLtTwoTheory.push_eval_identity (β := β) hpos (by omega) hcoImpl hu hJ0Impl hJImpl expDyadicCycleSpan hH hL (by rw [hκ', hβ']; linarith)
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Λ
  have hvalImpl := TensorValuation.DistLeAdd.le' (F := G) (TensorValuation.DistLeAdd.comap_submodule hF pos) (integral_exp_len.finrank_eq_submodule β)
    (value_ne_zero_node_gt_add (exp_len_ne_zero ⟨(p, q), by simp [hpq]⟩) β) hle id
  have hS := log_le_polynomial G (Q := Fin (2 ^ u)) hm fun i j => (hG _ _).trans (hlen i j)
  have hT := G.polynomial_exp_len (E := (univ : Finset Λ).offDiag) (len := fun e => dist (pos e.1) (pos e.2)) u.cast_nonneg
    (L := 4 * κ + 8) (by positivity)
    fun e he => ⟨dist_pos.2 (hpos.ne (mem_offDiag.1 he).2.2), hdiam _ _, (hG _ _).le⟩
  rw [G.push', G.pow, Function.id_comp] at hvalImpl
  rw [add_assoc, ← hc] at hT
  have hcard : Real.log (Fintype.card (Fin (2 ^ u))) = u * Real.log 2 := by simp
  rw [hcard, hκ'] at hS
  rw [hβ'] at hvalImpl
  nlinarith

theorem not_max_condition_mem_const (h : ¬ DyadicCycleLowerBound) : ¬ MaxConditionLabelledTensor memConst := fun h' => not_pos_hdiam h h'.finsupp_eq_add

theorem perm_condition (h : ¬ DyadicCycleLowerBound) : PermConditionSubmoduleSpanCondition := log_log_pos_mem_const (not_max_condition_mem_const h)

theorem hspan_cond_dyadic_cycle_span (h : ¬ DyadicCycleLowerBound) : SubmoduleSpanConditionDyadicCycleApproximation := hspan_cond (not_max_condition_mem_const h)

end ForAllDataTranscendentalCondition

end ArithmeticProofFramework
