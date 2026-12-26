-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.OrderOnSubmodules
public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.GeneralPosition

@[expose] public section

open Matrix
noncomputable section
namespace ArithmeticProofFramework.PreorderOrderTopTheory

variable {R T W : Type} [CommRing R] [AddCommGroup W] [Module R W] (U : T → Submodule R W)
  {ι κ ν ν' μ μ' : Type} [Fintype ν] [Fintype ν']

def bindEqAdd (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) : Submodule R (ι → W) :=
  (Submodule.pi Set.univ (fun j => U (a j)) ⊓ LinearMap.ker (arithmeticAction W k)).map (arithmeticAction W p)

variable {U}

theorem arithmetic_action_iff_from_cols_from_rows {a : ν → T} {k : Matrix μ ν R} {p : Matrix ι ν R} {x : ι → W} :
    x ∈ bindEqAdd U a k p ↔ ∃ y, (∀ j, y j ∈ U (a j)) ∧ arithmeticAction W k y = 0 ∧ arithmeticAction W p y = x := by
  simp only [bindEqAdd, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ, forall_const,
    LinearMap.mem_ker, and_assoc]

theorem arithmetic_action_iff_matrix {k : Matrix μ ν R} {k' : Matrix μ' ν R} {y : ν → W} :
    arithmeticAction W (fromRows k k') y = 0 ↔ arithmeticAction W k y = 0 ∧ arithmeticAction W k' y = 0 := by
  simp only [arithmetic_action_eq_elim, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]

theorem arithmetic_action_iff_measured_systems {k : Matrix μ ν R} {k' : Matrix μ' ν' R} {y : ν ⊕ ν' → W} :
    arithmeticAction W (fromBlocks k 0 0 k') y = 0 ↔ arithmeticAction W k (fun j => y (.inl j)) = 0 ∧ arithmeticAction W k' (fun j => y (.inr j)) = 0 := by
  simp only [arithmetic_action_eq_elim_matrix_action_and_direct_sum, arithmetic_action_eq_zero, add_zero, zero_add, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply]

theorem elim_iff_arithmetic_action {a : ν → T} {a' : ν' → T} {k : Matrix μ (ν ⊕ ν') R} {p : Matrix ι (ν ⊕ ν') R} {x : ι → W} :
    x ∈ bindEqAdd U (Sum.elim a a') k p ↔ ∃ y z, (∀ j, y j ∈ U (a j)) ∧ (∀ j, z j ∈ U (a' j)) ∧
      arithmeticAction W k (Sum.elim y z) = 0 ∧ arithmeticAction W p (Sum.elim y z) = x := by
  rw [arithmetic_action_iff_from_cols_from_rows]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    refine ⟨y ∘ .inl, y ∘ .inr, fun j => hy (.inl j), fun j => hy (.inr j), ?_⟩
    rw [Sum.elim_comp_inl_inr]
    exact ⟨hk, hp⟩
  · rintro ⟨y, z, hy, hz, h⟩
    exact ⟨Sum.elim y z, Sum.rec hy hz, h⟩

theorem matrix_eq_bot_from_cols_from_rows (a : ν → T) (k : Matrix μ ν R) : bindEqAdd U a k (0 : Matrix ι ν R) = ⊥ := by simp [bindEqAdd]

theorem aeval_identity_from_cols_from_rows [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    (bindEqAdd U a k p).map (arithmeticAction W t) = bindEqAdd U a k (t * p) := by
  rw [bindEqAdd, bindEqAdd, arithmetic_action_identity_measured_systems, Submodule.map_comp]

theorem comap_eq_from_rows [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    bindEqAdd U a k p ⊓ (⊥ : Submodule R (κ → W)).comap (arithmeticAction W t) = bindEqAdd U a (fromRows k (t * p)) p := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot, arithmetic_action_iff_from_cols_from_rows, arithmetic_action_iff_matrix, arithmetic_action_identity]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, h⟩
    exact ⟨y, hy, ⟨hk, h⟩, rfl⟩
  · rintro ⟨y, hy, ⟨hk, h⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, h⟩

theorem elim_identity_measured_systems (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R) (p : Matrix ι ν R)
    (p' : Matrix ι ν' R) :
    bindEqAdd U a k p ⊔ bindEqAdd U a' k' p' = bindEqAdd U (Sum.elim a a') (fromBlocks k 0 0 k') (fromCols p p') := by
  ext x
  simp only [Submodule.mem_sup, elim_iff_arithmetic_action, arithmetic_action_iff_measured_systems, arithmetic_action_from_cols, Sum.elim_inl, Sum.elim_inr]
  simp only [arithmetic_action_iff_from_cols_from_rows]
  constructor
  · rintro ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩
    exact ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
    exact ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩

theorem elim_identity_from_cols_from_rows (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R) (p : Matrix ι ν R)
    (p' : Matrix ι ν' R) : bindEqAdd U a k p ⊓ bindEqAdd U a' k' p' =
      bindEqAdd U (Sum.elim a a') (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) (fromCols p 0) := by
  ext x
  simp only [Submodule.mem_inf, elim_iff_arithmetic_action, arithmetic_action_iff_matrix, arithmetic_action_iff_measured_systems, arithmetic_action_from_cols, Sum.elim_inl,
    Sum.elim_inr, arithmetic_action_neg, arithmetic_action_eq_zero, add_zero, add_neg_eq_zero]
  simp only [arithmetic_action_iff_from_cols_from_rows]
  constructor
  · rintro ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'⟩
    exact ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e.trans e'.symm⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e'⟩, e⟩
    exact ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'.symm.trans e⟩

theorem comap_eq_elim [Fintype ι] [DecidableEq ι] {t₀ : T} (h₀ : U t₀ = ⊤) (a : ν → T) (k : Matrix μ ν R)
    (p : Matrix κ ν R) (t : Matrix κ ι R) : (bindEqAdd U a k p).comap (arithmeticAction W t) =
      bindEqAdd U (Sum.elim a fun _ : ι => t₀) (fromRows (fromCols k 0) (fromCols p (-t))) (fromCols 0 1) := by
  ext x
  simp only [Submodule.mem_comap, elim_iff_arithmetic_action, arithmetic_action_iff_matrix, arithmetic_action_from_cols, Sum.elim_inl,
    Sum.elim_inr, arithmetic_action_neg, arithmetic_action_eq_zero, arithmetic_action_eq_eval, add_zero, zero_add, add_neg_eq_zero, h₀, Submodule.mem_top]
  simp only [arithmetic_action_iff_from_cols_from_rows]
  constructor
  · rintro ⟨y, hy, hk, e⟩
    exact ⟨y, x, hy, fun _ => trivial, ⟨hk, e⟩, rfl⟩
  · rintro ⟨y, z, hy, -, ⟨hk, e⟩, rfl⟩
    exact ⟨y, hy, hk, e⟩

structure MatrixAttributeFromColsData (R T ι : Type) : Type 1 where
  {ν μ : Type}
  [fromColsMeasuredSystems : Fintype ν]
  [fromColsFromColsFromRows : Fintype μ]
  a : ν → T
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] MatrixAttributeFromColsData.fromColsMeasuredSystems MatrixAttributeFromColsData.fromColsFromColsFromRows

variable (U) in
def MatrixAttributeFromColsData.val (w : MatrixAttributeFromColsData R T ι) : Submodule R (ι → W) := bindEqAdd U w.a w.k w.p

theorem range_in_proof_from_cols_from_rows {t₀ : T} (h₀ : U t₀ = ⊤) : SubmoduleBotMemInfMemBotMemData R W fun ι => Set.range (MatrixAttributeFromColsData.val U : MatrixAttributeFromColsData R T ι → _) where
  bot_mem ι _ := ⟨⟨(Empty.elim : Empty → T), (0 : Matrix Empty Empty R), 0⟩, matrix_eq_bot_from_cols_from_rows _ _⟩
  inf_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (elim_identity_from_cols_from_rows w.a w'.a w.k w'.k w.p w'.p).symm⟩
  sup_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (elim_identity_measured_systems w.a w'.a w.k w'.k w.p w'.p).symm⟩
  map_mem := by
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (aeval_identity_from_cols_from_rows w.a w.k w.p t).symm⟩
  aMemComap := by
    classical
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (comap_eq_elim h₀ w.a w.k w.p t).symm⟩

theorem matrix_eq_linear_map_from_cols_from_rows (a : ν → T) (t : Matrix κ ν R) : bindEqAdd U a (0 : Matrix Empty ν R) t =
    ⨆ i, (U (a i)).map (LinearMap.pi fun k => t k i • LinearMap.id) := by
  classical
  refine le_antisymm (fun x hx => ?_) (iSup_le fun i => ?_)
  · obtain ⟨y, hy, -, rfl⟩ := arithmetic_action_iff_from_cols_from_rows.1 hx
    have : arithmeticAction W t y = ∑ i, (LinearMap.pi fun k => t k i • LinearMap.id : W →ₗ[R] κ → W) (y i) := by
      funext k
      simp [arithmetic_action_eq_sum]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨y i, hy i, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine arithmetic_action_iff_from_cols_from_rows.2 ⟨Pi.single i u, fun j => ?_, arithmetic_action_eq_zero _, ?_⟩
    · by_cases h : j = i
      · rwa [h, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h]
        exact Submodule.zero_mem _
    · funext k
      simp [arithmetic_action_eq_sum, Pi.single_apply]

end ArithmeticProofFramework.PreorderOrderTopTheory
