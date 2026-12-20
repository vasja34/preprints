-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.FlatHG
public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.ConvexHullLeSum

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace Flat
variable (F : Flat) {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

private theorem convex_on_univ_vleft_identity : ConvexOn ℝ Set.univ fun y : V → EuclideanPlane => F.g y := by
  have h := (F.polynomial_gt (equalityTensor (A := Bool) (univ : Finset V))).smul (inv_nonneg.2 (Real.log_nonneg one_le_two))
  simpa only [TensorValuation.g, div_eq_inv_mul, smul_eq_mul] using h

private theorem add_identity_vleft_identity (y : V → EuclideanPlane) (c : EuclideanPlane) : F.g (fun v => y v + c) = F.g y :=
  congrArg (· / Real.log 2) (F.eval_identity_flat_hg (labelledTensor (equalityTensor (A := Bool) (univ : Finset V)) y) c)

private theorem add_bound_vleft_identity {W Z : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {y : V → EuclideanPlane} {y' : V' → EuclideanPlane} {w : W → EuclideanPlane} {z : Z → EuclideanPlane} (hw : Set.range w ⊆ Set.range y ∪ Set.range y')
    (hz : Set.range z ⊆ Set.range y ∩ Set.range y') : F.g w + F.g z ≤ F.g y + F.g y' := by
  classical
  let u : V ⊕ V' → EuclideanPlane := Sum.elim y y'
  let S : Finset (V ⊕ V') := univ.filter fun a => u a ∈ Set.range y
  let T : Finset (V ⊕ V') := univ.filter fun a => u a ∈ Set.range y'
  have hS : ∀ a, a ∈ S ↔ u a ∈ Set.range y := fun a => mem_filter_univ a
  have hT : ∀ a, a ∈ T ↔ u a ∈ Set.range y' := fun a => mem_filter_univ a
  have hinterImpl : ∀ c, ∃ a ∈ S ∩ T, u a = z c := fun c => by
    obtain ⟨⟨v, hvImpl⟩, h'⟩ := hz (Set.mem_range_self c)
    exact ⟨.inl v, mem_inter.2 ⟨(hS _).2 ⟨v, rfl⟩, (hT _).2 (hvImpl ▸ h' :)⟩, hvImpl⟩
  have hNeInProof : (S ∩ T).Nonempty := (hinterImpl (Classical.arbitrary Z)).imp fun _ h => h.1
  have h1 : F.g w ≤ F.g fun a : (S ∪ T : Finset _) => u a := F.is_empty_or_nonempty_zero_div_le fun p hp => by
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := hw hp
    · exact ⟨⟨.inl v, mem_union_left _ ((hS _).2 ⟨v, rfl⟩)⟩, rfl⟩
    · exact ⟨⟨.inr v, mem_union_right _ ((hT _).2 ⟨v, rfl⟩)⟩, rfl⟩
  have h2 : F.g z ≤ F.g fun a : (S ∩ T : Finset _) => u a := F.is_empty_or_nonempty_zero_div_le <| Set.range_subset_iff.2 fun c => by
    obtain ⟨a, ha, h⟩ := hinterImpl c
    exact ⟨⟨a, ha⟩, h⟩
  have h3 : (F.g fun a : S => u a) ≤ F.g y := F.is_empty_or_nonempty_zero_div_le <| Set.range_subset_iff.2 fun a => (hS _).1 a.2
  have h4 : (F.g fun a : T => u a) ≤ F.g y' := F.is_empty_or_nonempty_zero_div_le <| Set.range_subset_iff.2 fun a => (hT _).1 a.2
  linarith [F.add_bound_mul_le_add u S T hNeInProof]

theorem hconv_convex_le {y : V → EuclideanPlane} {y' : V' → EuclideanPlane} (h : Set.range y ⊆ convexHull ℝ (Set.range y')) :
    F.g y ≤ F.g y' := by
  have hconv : Convex ℝ {z ∈ (Set.univ : Set (V → EuclideanPlane)) | F.g z ≤ F.g y'} := F.convex_on_univ_vleft_identity.convex_le _
  have hsub : (Set.univ.pi fun _ : V => Set.range y') ⊆ {z ∈ (Set.univ : Set (V → EuclideanPlane)) | F.g z ≤ F.g y'} :=
    fun z hz => ⟨trivial, F.is_empty_or_nonempty_zero_div_le (Set.range_subset_iff.2 fun v => hz v trivial)⟩
  exact (convexHull_min hsub hconv (mem_convexHull_pi fun v _ => h (Set.mem_range_self v))).2

theorem add_le_range_vleft_identity (n : ℕ) (v : ℕ → EuclideanPlane) :
    2 * F.g (fun i : Fin (n + 1) => v i) ≤ ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) := by
  induction n with
  | zero =>
    have h : F.g (fun i : Fin (0 + 1) => v i) ≤ F.d (v 0) (v 0) :=
      F.is_empty_or_nonempty_zero_div_le (Set.range_subset_iff.2 fun i => ⟨0, by rw [Fin.fin_one_eq_zero i]; rfl⟩)
    rw [F.value_eq_zero_algebra_map_identity] at h
    rw [sum_range_zero, dist_self]
    linarith
  | succ n ih =>
    have hglue : F.g (fun i : Fin (n + 1 + 1) => v i) + F.d (v 0) (v n) ≤
        F.g (fun i : Fin (n + 1) => v i) + F.g ![v 0, v n, v (n + 1)] := by
      refine F.add_bound_vleft_identity (Set.range_subset_iff.2 fun i => ?_) (Set.range_subset_iff.2 fun i => ?_)
      · induction i using Fin.lastCases with
        | last => exact .inr ⟨2, rfl⟩
        | cast i => exact .inl ⟨i, rfl⟩
      · fin_cases i
        · exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
        · exact ⟨⟨Fin.last n, rfl⟩, ⟨1, rfl⟩⟩
    have htriImpl := F.mul_le_add_labelled_tensors (v 0) (v n) (v (n + 1))
    simp only [F.d_eq_dist] at hglue htriImpl
    rw [sum_range_succ]
    linarith [dist_comm (v 0) (v n)]

private noncomputable def univInProof (y : V → EuclideanPlane) (s : EuclideanPlane) (n : ℕ) : ℝ :=
  F.g fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s

private theorem univ_bound_label_space_geometry [Nonempty V] (y : V → EuclideanPlane) (s : EuclideanPlane) (n : ℕ) :
    F.univInProof y s (n + 2) + F.univInProof y s n ≤ 2 * F.univInProof y s (n + 1) := by
  have hstepImpl : ∀ (v : V) (j : ℕ), y v + (j : ℝ) • s + s = y v + ((j + 1 : ℕ) : ℝ) • s := fun v j => by
    rw [Nat.cast_succ, add_smul, one_smul, add_assoc]
  have h := F.add_bound_vleft_identity (y := fun p : V × Fin (n + 2) => y p.1 + (p.2 : ℝ) • s)
    (y' := fun p : V × Fin (n + 2) => y p.1 + (p.2 : ℝ) • s + s)
    (w := fun p : V × Fin (n + 3) => y p.1 + (p.2 : ℝ) • s)
    (z := fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s + s)
    (Set.range_subset_iff.2 fun ⟨v, j⟩ => by
      induction j using Fin.cases with
      | zero => exact .inl ⟨(v, 0), rfl⟩
      | succ j => exact .inr ⟨(v, j), hstepImpl v j⟩)
    (Set.range_subset_iff.2 fun ⟨v, j⟩ => ⟨⟨(v, j.succ), (hstepImpl v j).symm⟩, ⟨(v, j.castSucc), rfl⟩⟩)
  rw [F.add_identity_vleft_identity, F.add_identity_vleft_identity] at h
  rw [two_mul]
  exact h

private theorem univ_bound_vleft_identity [Nonempty V] (y : V → EuclideanPlane) (s : EuclideanPlane) (n : ℕ) :
    F.univInProof y s n ≤ F.univInProof y s 0 + n * (F.univInProof y s 1 - F.univInProof y s 0) := by
  have hMvPolynomialEqK : ∀ k, F.univInProof y s (k + 1) - F.univInProof y s k ≤ F.univInProof y s 1 - F.univInProof y s 0 := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => linarith [F.univ_bound_label_space_geometry y s k]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith [hMvPolynomialEqK n]

private theorem norm_le_univ [Nonempty V] (y : V → EuclideanPlane) (s : EuclideanPlane) (n : ℕ) : n * ‖s‖ ≤ F.univInProof y s n := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := F.insert_subset_iff_le (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s) (v, Fin.last n) (v, 0)
  rw [F.d_eq_dist] at h
  simpa [norm_smul, univInProof] using h

theorem norm_le_add_vleft_identity [Nonempty V] (y : V → EuclideanPlane) (s : EuclideanPlane) :
    F.g y + ‖s‖ ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 := by
  have h0 : F.g y ≤ F.univInProof y s 0 := F.is_empty_or_nonempty_zero_div_le (Set.range_subset_iff.2 fun v => ⟨(v, 0), by simp⟩)
  have h1 : F.univInProof y s 1 ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 :=
    F.is_empty_or_nonempty_zero_div_le <| Set.range_subset_iff.2 fun ⟨v, j⟩ => by
      fin_cases j
      · exact ⟨(v, false), by simp⟩
      · exact ⟨(v, true), by simp⟩
  have equationInProof : ‖s‖ ≤ F.univInProof y s 1 - F.univInProof y s 0 := by
    by_contra hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (F.univInProof y s 0 / (‖s‖ - (F.univInProof y s 1 - F.univInProof y s 0)))
    rw [div_lt_iff₀ (sub_pos.2 (not_le.1 hlt))] at hn
    linarith [F.norm_le_univ y s n, F.univ_bound_vleft_identity y s n]
  linarith

theorem sum_gt_vleft_identity {n : ℕ} (c : EuclideanPlane) (s : Fin n → EuclideanPlane) :
    ∑ i, ‖s i‖ ≤ F.g fun b : Fin n → Bool => c + ∑ i, (if b i then s i else 0) := by
  induction n with
  | zero => simpa using F.value_nonneg_label_space_geometry _
  | succ n ih =>
    have haddImpl := F.norm_le_add_vleft_identity (fun b : Fin n → Bool => c + ∑ i, (if b i then s i.succ else 0)) (s 0)
    rw [Fin.sum_univ_succ, add_comm]
    refine (add_le_add_left (ih fun i => s i.succ) _).trans (haddImpl.trans (F.is_empty_or_nonempty_zero_div_le ?_))
    rintro _ ⟨⟨b, b₀⟩, rfl⟩
    refine ⟨Fin.cons b₀ b, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    abel

theorem midpoint_le_add [Nonempty V] [Nonempty V'] (y : V → EuclideanPlane) (y' : V' → EuclideanPlane) :
    F.g (fun p : V × V' => midpoint ℝ (y p.1) (y' p.2)) ≤ (F.g y + F.g y') / 2 := by
  have h := F.convex_on_univ_vleft_identity.2 (Set.mem_univ fun p : V × V' => y p.1) (Set.mem_univ fun p : V × V' => y' p.2)
    one_half_pos.le one_half_pos.le (add_halves 1)
  have e : (fun p : V × V' => midpoint ℝ (y p.1) (y' p.2)) =
      (1 / 2 : ℝ) • (fun p : V × V' => y p.1) + (1 / 2 : ℝ) • fun p : V × V' => y' p.2 := by
    funext p
    simp [midpoint_eq_smul_add]
  have h1 : (F.g fun p : V × V' => y p.1) ≤ F.g y := F.is_empty_or_nonempty_zero_div_le (Set.range_subset_iff.2 fun p => ⟨p.1, rfl⟩)
  have h2 : (F.g fun p : V × V' => y' p.2) ≤ F.g y' := F.is_empty_or_nonempty_zero_div_le (Set.range_subset_iff.2 fun p => ⟨p.2, rfl⟩)
  simp only [smul_eq_mul] at h
  rw [e]
  linarith

theorem vleft_bound_vleft_identity [Nonempty V] (y : V → EuclideanPlane) : F.g y ≤ vleft y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, v, h1, h2⟩ := range_le_vleft y hε
  have e : v '' Set.Iic n = Set.range fun i : Fin (n + 1) => v i := by
    ext p
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, Nat.lt_succ_of_le hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, Nat.le_of_lt_succ i.2, h⟩⟩
  linarith [F.hconv_convex_le (e ▸ h1), F.add_le_range_vleft_identity n v]

theorem vleft_identity [Nonempty V] (y : V → EuclideanPlane) : F.g y = vleft y := by
  refine le_antisymm (F.vleft_bound_vleft_identity y) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨n, c, s, h1, h2⟩ := convex_hull_le_sum y (half_pos hε)
  have h3 := F.hconv_convex_le (y := fun b : Fin n → Bool => c + ∑ i, (if b i then s i else 0))
    (Set.range_subset_iff.2 h1)
  linarith [F.sum_gt_vleft_identity c s, F.midpoint_le_add y fun v => -y v, F.vleft_bound_vleft_identity fun v => -y v, vleft_identity_convex_hull_le_sum y]

end Flat

end ArithmeticProofFramework
