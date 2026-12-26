-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeRank
public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeSize

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.EvalIdentityCastNeZeroCondition
open SubmoduleSystem SubmoduleSystem.Sub
variable (T : ClosedSubmoduleSystem) {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev subInProof (φ : ℝ) (ι : Type) [Fintype ι] : T.toSubmoduleSystem.Sub ι := T.scale φ (T.o.pow ι)

theorem shift_eq_a (A : T.L ι) : T.shift 0 ι A = A :=
  (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
theorem h_ss_identity_mem : T.o.pow ι ∈ T.C ι := T.L_le_C ι (T.pow_mem ι)
theorem shift_identity_shift_add_bot_mem (φ : ℝ) : subInProof T φ ι = (T.shift (-φ) ι ⟨_, T.pow_mem ι⟩).1 := T.scale_eq_shift_neg φ ⟨_, T.pow_mem ι⟩
theorem add_identity_shift_add_bot_mem (ϑ φ : ℝ) : T.scale ϑ (subInProof T φ ι) = subInProof T (ϑ + φ) ι := by
  rw [shift_identity_shift_add_bot_mem, shift_identity_shift_add_bot_mem, T.scale_eq_shift_neg, ← T.shift_add, neg_add]
theorem shift_monotone_le {φ φ' : ℝ} (h : φ ≤ φ') : subInProof T φ' ι ≤ subInProof T φ ι := by
  have := (T.shift (-φ') ι).monotone (show (⟨_, T.pow_mem ι⟩ : T.L ι) ≤ T.shift (φ' - φ) ι ⟨_, T.pow_mem ι⟩ from
    (T.pow_le_shift_and_rel_eq (φ' - φ) ι (sub_nonneg.2 h)).1)
  rw [← T.shift_add, show -φ' + (φ' - φ) = -φ by ring] at this
  rw [shift_identity_shift_add_bot_mem, shift_identity_shift_add_bot_mem]
  exact this
theorem rel_eq_enn_real_filtration_heights {φ : ℝ} (h : 0 ≤ φ) : T.rel (T.o.pow ι) (subInProof T φ ι) = ENNReal.ofReal (φ * Fintype.card ι) := by
  have := T.rel_shift_shift φ ι ⟨_, T.pow_mem ι⟩ (T.shift (-φ) ι ⟨_, T.pow_mem ι⟩)
  rw [← T.shift_add, add_neg_cancel, shift_eq_a, (T.pow_le_shift_and_rel_eq φ ι h).2] at this
  rw [shift_identity_shift_add_bot_mem, this]

variable {T}
theorem rel_identity_shift_add_bot_mem {X Y : T.toSubmoduleSystem.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel X Y = ⨆ φ : ℝ, T.rel (X ⊔ subInProof T φ ι) (Y ⊔ subInProof T φ ι) := by
  refine le_antisymm ?_ (iSup_le fun φ => T.rel_le_enn_real _ _ _)
  rw [T.rel_eq_iSup_rel_sup_scale X hX Y hY]
  refine iSup_le fun n => le_iSup_of_le (n : ℝ) (le_of_eq ?_)
  rw [← T.rel_identity (X ⊔ _), sup_sup_distrib_right X Y]
theorem s_bound {X Y : T.toSubmoduleSystem.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, 0 ≤ φ → X ≤ Y ⊔ subInProof T φ ι) : X ≤ Y := by
  refine T.strict ?_
  rw [T.rel_eq_iSup_rel_sup_scale X hX Y hY]
  exact le_zero_iff.1 (iSup_le fun n =>
    (T.rel_eq_zero_of_le (sup_le (sup_le (h n n.cast_nonneg) le_sup_left) le_sup_right)).le)
theorem s_identity_sub_eq_app {X Y : T.toSubmoduleSystem.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, X ⊔ subInProof T φ ι = Y ⊔ subInProof T φ ι) : X = Y :=
  le_antisymm (s_bound hX hY fun φ _ => h φ ▸ le_sup_left) (s_bound hY hX fun φ _ => h φ ▸ le_sup_left)
theorem shift_identity_filtration_heights (ϑ φ : ℝ) {X : T.toSubmoduleSystem.Sub ι} (hX : X ∈ T.C ι) :
    T.scale ϑ X ⊔ subInProof T φ ι = (T.shift (-ϑ) ι ⟨_, T.sup_scale_mem_L (φ - ϑ) X hX⟩).1 :=
  (T.scale_sup_scale ϑ φ X hX).trans (T.scale_eq_shift_neg ϑ ⟨_, T.sup_scale_mem_L (φ - ϑ) X hX⟩)
theorem rel_eq_enn_real (ϑ : ℝ) {X Y : T.toSubmoduleSystem.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel (T.scale ϑ X) (T.scale ϑ Y) = T.rel X Y := by
  rw [rel_identity_shift_add_bot_mem (T.scale_mem_C ϑ X hX) (T.scale_mem_C ϑ Y hY), rel_identity_shift_add_bot_mem hX hY,
    ← (Equiv.subRight ϑ).iSup_comp (g := fun φ => T.rel (X ⊔ subInProof T φ ι) (Y ⊔ subInProof T φ ι))]
  refine iSup_congr fun φ => ?_
  rw [shift_identity_filtration_heights ϑ φ hX, shift_identity_filtration_heights ϑ φ hY, T.rel_shift_shift]
  rfl
theorem iff_strict_sub (ϑ : ℝ) {X Y : T.toSubmoduleSystem.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.scale ϑ X ≤ T.scale ϑ Y ↔ X ≤ Y :=
  ⟨fun h => T.strict (by rw [← rel_eq_enn_real ϑ hX hY, T.rel_eq_zero_of_le h]),
    fun h => T.strict (by rw [rel_eq_enn_real ϑ hX hY, T.rel_eq_zero_of_le h])⟩
theorem sub_eq_bot_range_gt_rel (ϑ : ℝ) : T.scale ϑ (⊥ : T.toSubmoduleSystem.Sub ι) = ⊥ :=
  s_identity_sub_eq_app (T.scale_mem_C ϑ _ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => by
    rw [T.scale_sup_scale ϑ φ _ (T.bot_mem' ι), bot_sup_eq, bot_sup_eq, add_identity_shift_add_bot_mem, add_sub_cancel]
theorem equiv_identity_shift_add_bot_mem (ϑ sumSubtypeAddSumSubtype : ℝ) {X : T.toSubmoduleSystem.Sub ι} (hX : X ∈ T.C ι) : T.scale ϑ (T.scale sumSubtypeAddSumSubtype X) = T.scale (ϑ + sumSubtypeAddSumSubtype) X :=
  s_identity_sub_eq_app (T.scale_mem_C _ _ (T.scale_mem_C _ _ hX)) (T.scale_mem_C _ _ hX) fun φ => by
    rw [T.scale_sup_scale ϑ φ _ (T.scale_mem_C _ _ hX), shift_identity_filtration_heights sumSubtypeAddSumSubtype _ hX, T.scale_eq_shift_neg, ← T.shift_add, shift_identity_filtration_heights _ _ hX]
    simp only [neg_add, sub_sub]
theorem shift_identity_sup_eq_right_le_shift_add_bot_mem (t : Matrix κ ι ℤ) (φ : ℝ) : (subInProof T φ ι).map t ≤ subInProof T φ κ := by
  have := T.shift_map_sup (-φ) t ⟨_, T.pow_mem ι⟩ ⟨_, T.pow_mem κ⟩
  simp only [sup_eq_right.2 (arithmetic_action_sum_mem_le t T.o)] at this
  rw [shift_identity_shift_add_bot_mem, shift_identity_shift_add_bot_mem]
  exact le_sup_left.trans this.ge
theorem map_matrix_eq_units (ϑ : ℝ) (t : Matrix κ ι ℤ) {X : T.toSubmoduleSystem.Sub ι} (hX : X ∈ T.C ι) :
    T.scale ϑ (X.map t) = (T.scale ϑ X).map t :=
  s_identity_sub_eq_app (T.scale_mem_C _ _ (T.map_mem_C t X hX)) (T.map_mem_C t _ (T.scale_mem_C _ _ hX)) fun φ => by
    have e : ∀ (ψ : ℝ) (Z : T.toSubmoduleSystem.Sub ι), (Z ⊔ subInProof T ψ ι).map t ⊔ subInProof T ψ κ = Z.map t ⊔ subInProof T ψ κ := fun ψ Z => by
      rw [Sub.sub_direct_sum_submodules, sup_assoc, sup_eq_right.2 (shift_identity_sup_eq_right_le_shift_add_bot_mem t ψ)]
    have := T.shift_map_sup (-ϑ) t ⟨_, T.sup_scale_mem_L (φ - ϑ) X hX⟩ (T.shift (-(φ - ϑ)) κ ⟨_, T.pow_mem κ⟩)
    rw [← shift_identity_filtration_heights ϑ φ hX, ← T.shift_add, show -ϑ + -(φ - ϑ) = -φ by ring, ← shift_identity_shift_add_bot_mem T φ, e] at this
    rw [shift_identity_filtration_heights ϑ φ (T.map_mem_C t X hX), ← this]
    simp only [← shift_identity_shift_add_bot_mem, e]

theorem rel_distinct_shift_add_bot_mem {X : T.toSubmoduleSystem.Sub ι} (hX : T.IsPure X) {φ : ℝ} (h : 0 ≤ φ) : T.rel X (subInProof T φ ι) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.rel_bound_enn_real hX.2.1 _).trans (rel_eq_enn_real_filtration_heights T h).le)
theorem rel_identity_is_pure {X : T.toSubmoduleSystem.Sub ι} (hX : T.IsPure X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.scale φ X) = T.rel X (subInProof T φ ι) := by rw [← hX.2.2 φ h, T.rel_inf]
theorem x_bound_shift_add_bot_mem {X : T.toSubmoduleSystem.Sub ι} (hX : T.IsPure X) {φ : ℝ} (h : 0 ≤ φ) : T.scale φ X ≤ X :=
  hX.2.2 φ h ▸ inf_le_left
theorem mul_identity_shift_add_bot_mem {l : ℝ → ℝ} (haddImpl : ∀ a b, 0 ≤ a → 0 ≤ b → l (a + b) = l a + l b)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ l a) {a : ℝ} (ha : 0 ≤ a) : l a = a * l 1 := by
  have h0 : l 0 = 0 := by simpa using haddImpl 0 0 le_rfl le_rfl
  have hn : ∀ (n : ℕ) b, 0 ≤ b → l (n * b) = n * l b := fun n b hb => by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ, add_one_mul, haddImpl _ _ (by positivity) hb, ih, add_one_mul]
  have mono : ∀ b c, 0 ≤ b → b ≤ c → l b ≤ l c := fun b c hb hbc => by
    have := haddImpl b (c - b) hb (sub_nonneg.2 hbc)
    rw [add_sub_cancel] at this
    linarith [hpos (c - b) (sub_nonneg.2 hbc)]
  have key : ∀ n : ℕ, n * |l a - a * l 1| ≤ l 1 := fun n => by
    have hna : 0 ≤ n * a := by positivity
    have h₁ := Nat.floor_le hna
    have h₂ := (Nat.lt_floor_add_one (n * a)).le
    have h₃ := mono _ _ (Nat.cast_nonneg _) h₁
    have h₄ := mono _ _ hna h₂
    have h₅ := hn ⌊n * a⌋₊ 1 zero_le_one
    have h₆ := haddImpl (⌊n * a⌋₊ : ℝ) 1 (Nat.cast_nonneg _) zero_le_one
    have h₇ := hpos 1 zero_le_one
    rw [mul_one] at h₅
    rw [hn n a ha] at h₃ h₄
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h₁ h₇, mul_le_mul_of_nonneg_right h₂ h₇]
  by_contra hNeInProof
  obtain ⟨n, hlt⟩ := exists_nat_gt (l 1 / |l a - a * l 1|)
  exact (key n).not_gt ((div_lt_iff₀ (abs_pos.2 (sub_ne_zero.2 hNeInProof))).1 hlt)
theorem rel_eq_enn_real_to_submodule_system {X : T.toSubmoduleSystem.Sub ι} (hX : T.IsPure X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (subInProof T φ ι) = ENNReal.ofReal (φ * T.localRank X) := by
  have := mul_identity_shift_add_bot_mem (l := fun a => (T.rel X (subInProof T a ι)).toReal) (fun a b ha hb => ?_)
    (fun _ _ => ENNReal.toReal_nonneg) h
  · rw [ClosedSubmoduleSystem.localRank, ← this, ENNReal.ofReal_toReal (rel_distinct_shift_add_bot_mem hX h)]
  · have hle : T.scale (a + b) X ≤ T.scale a X := by
      rw [← equiv_identity_shift_add_bot_mem a b hX.1]
      exact (iff_strict_sub a (T.scale_mem_C _ _ hX.1) hX.1).2 (x_bound_shift_add_bot_mem hX hb)
    rw [← ENNReal.toReal_add (rel_distinct_shift_add_bot_mem hX ha) (rel_distinct_shift_add_bot_mem hX hb), ← rel_identity_is_pure hX ha,
      ← rel_identity_is_pure hX hb, ← rel_identity_is_pure hX (add_nonneg ha hb), T.rel_add hle (x_bound_shift_add_bot_mem hX ha),
      ← equiv_identity_shift_add_bot_mem a b hX.1, rel_eq_enn_real a hX.1 (T.scale_mem_C _ _ hX.1)]
theorem rel_eq_enn_real_trans {X : T.toSubmoduleSystem.Sub ι} (hX : T.IsPure X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.scale φ X) = ENNReal.ofReal (φ * T.localRank X) := by rw [rel_identity_is_pure hX h, rel_eq_enn_real_to_submodule_system hX h]
theorem x_eq_y_shift_add_bot_mem {X Y : T.toSubmoduleSystem.Sub ι} (hX : T.IsPure X) (hY : T.IsPure Y) (h : X ≤ Y) (hr : T.localRank X = T.localRank Y) :
    X = Y := by
  refine le_antisymm h (s_bound hY.1 hX.1 fun φ hφ => T.strict ?_)
  have e := T.rel_add (le_sup_right : subInProof T φ ι ≤ X ⊔ subInProof T φ ι) (sup_le_sup_right h (subInProof T φ ι))
  rw [T.rel_identity, T.rel_identity, rel_eq_enn_real_to_submodule_system hX hφ, rel_eq_enn_real_to_submodule_system hY hφ, hr] at e
  have e' : T.rel (Y ⊔ subInProof T φ ι) (X ⊔ subInProof T φ ι) = 0 :=
    (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (by rw [← e, zero_add])
  exact le_zero_iff.1 ((T.rel_bound_enn_real le_sup_left _).trans e'.le)
theorem sub_eq_zero_direct_sum_submodules : T.IsPure (⊥ : T.toSubmoduleSystem.Sub ι) :=
  ⟨T.bot_mem' ι, bot_le, fun ϑ _ => by rw [bot_inf_eq, sub_eq_bot_range_gt_rel]⟩
theorem sub_eq_zero_shift_add_bot_mem : T.localRank (⊥ : T.toSubmoduleSystem.Sub ι) = 0 := by rw [ClosedSubmoduleSystem.localRank, T.rel_eq_zero_of_le bot_le, ENNReal.toReal_zero]
theorem is_pure_pow_and_rank : T.IsPure (T.o.pow ι) :=
  ⟨h_ss_identity_mem T, le_rfl, fun ϑ h => inf_eq_right.2 <| by
    have := shift_monotone_le T (ι := ι) h
    rwa [shift_identity_shift_add_bot_mem T 0, neg_zero, shift_eq_a] at this⟩
theorem card_identity_shift_add_bot_mem : T.localRank (T.o.pow ι) = Fintype.card ι := by
  rw [ClosedSubmoduleSystem.localRank, rel_eq_enn_real_filtration_heights T zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
theorem rel_eq_enn_real_shift_add_bot_mem (t : Matrix κ ι ℤ) {X : T.toSubmoduleSystem.Sub ι} (hX : T.IsPure X) (hK : T.IsPure (X ⊓ comap t ⊥))
    {ϑ : ℝ} (h : 0 ≤ ϑ) : T.rel (X.map t) (T.scale ϑ (X.map t)) + ENNReal.ofReal (ϑ * T.localRank (X ⊓ comap t ⊥)) =
      ENNReal.ofReal (ϑ * T.localRank X) := by
  rw [map_matrix_eq_units ϑ t hX.1, ← rel_eq_enn_real_trans hX h, T.rel_identity_enn_real t (x_bound_shift_add_bot_mem hX h),
    ← rel_eq_enn_real_to_submodule_system hK h, ← hX.2.2 ϑ h]
  congr 1
  exact T.rel_identity_anti (by rw [← inf_assoc, inf_right_comm X _ X, inf_idem])

end ArithmeticProofFramework.EvalIdentityCastNeZeroCondition
