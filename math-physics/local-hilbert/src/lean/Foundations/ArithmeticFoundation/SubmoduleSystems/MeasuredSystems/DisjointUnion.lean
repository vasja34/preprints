-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.OrderOnSubmodules

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.CompLeftFromRowsTheory
open SubmoduleSystem
universe u
variable {R : Type} [CommRing R] {M N : SubmoduleSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def InrInlConditionDisjointUnion (Γ : M.Sub (Unit ⊕ Unit)) (f : M.W →ₗ[R] M.W) : Prop := ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ()))

theorem InrInlConditionDisjointUnion.sub_eq {Γ Δ : M.Sub (Unit ⊕ Unit)} {f} (h : InrInlConditionDisjointUnion Γ f) (h' : InrInlConditionDisjointUnion Δ f) : Γ = Δ :=
  Sub.ext fun x => (h x).trans (h' x).symm

theorem InrInlConditionDisjointUnion.height_eq_finrank_disjoint_union {Γ : M.Sub (Unit ⊕ Unit)} {f g} (h : InrInlConditionDisjointUnion Γ f) (h' : InrInlConditionDisjointUnion Γ g) : f = g :=
  LinearMap.ext fun w => (h' (Sum.elim (fun _ => w) fun _ => f w)).1 ((h _).2 rfl)

theorem InrInlConditionDisjointUnion.disjoint_union_impl {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : InrInlConditionDisjointUnion Γ f) : Γ.map (selImpl R Sum.inl) = ⊤ :=
  top_unique fun y _ => Sub.sel_iff.2 ⟨Sum.elim y fun _ => f (y ()), (h _).2 rfl, rfl⟩

theorem InrInlConditionDisjointUnion.derivative_eq_hahn_series {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : InrInlConditionDisjointUnion Γ f) :
    Γ ⊓ Sub.comap (selImpl R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
  have left : x (.inl ()) = 0 := congrFun (Sub.comap_submodule_iff_order_on_submodules.1 hx.2) ()
  have right : x (.inr ()) = 0 := by rw [(h x).1 hx.1, left, map_zero]
  funext k
  cases k
  exacts [left, right]

theorem exists_linear_map_proj {Γ : M.Sub (Unit ⊕ Unit)} (total : Γ.map (selImpl R Sum.inl) = ⊤)
    (single : Γ ⊓ Sub.comap (selImpl R Sum.inl) ⊥ = ⊥) : ∃ f, InrInlConditionDisjointUnion Γ f := by
  let p : Γ.1 →ₗ[R] M.W := LinearMap.proj (Sum.inl ()) ∘ₗ Γ.1.subtype
  have inj : Function.Injective p := (injective_iff_map_eq_zero p).2 fun x hx =>
    Subtype.ext (single.le ⟨x.2, Sub.comap_submodule_iff_order_on_submodules.2 (funext fun _ => hx)⟩)
  have surj : Function.Surjective p := fun w => by
    have mem : (fun _ => w) ∈ (Γ.map (selImpl R Sum.inl)).1 := total.ge trivial
    obtain ⟨x, hx, e⟩ := Sub.sel_iff.1 mem
    exact ⟨⟨x, hx⟩, congrFun e ()⟩
  let e := LinearEquiv.ofBijective p ⟨inj, surj⟩
  refine ⟨LinearMap.proj (Sum.inr ()) ∘ₗ Γ.1.subtype ∘ₗ e.symm.toLinearMap, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact congrArg (fun y : Γ.1 => y.1 (.inr ())) (e.symm_apply_apply ⟨x, hx⟩).symm
  · refine Set.mem_of_eq_of_mem (funext fun k => ?_) (e.symm (x (.inl ()))).2
    cases k
    exacts [(e.apply_symm_apply _).symm, hx]

theorem InrInlConditionDisjointUnion.e_nn_real_identity {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : InrInlConditionDisjointUnion Γ f) (φ : M.Hom N) : ∃ g, InrInlConditionDisjointUnion (φ.app _ Γ) g :=
  exists_linear_map_proj (by rw [← φ.app_map, h.disjoint_union_impl, φ.app_eq_top])
    (by rw [← φ.app_eq_bot, ← φ.app_comap, ← φ.app_identity, h.derivative_eq_hahn_series, φ.app_eq_bot])

def evalEqZero (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) : M.Sub μ := Γ.comap (selImpl R (Sum.elim (fun _ => a) fun _ => b))

theorem InrInlConditionDisjointUnion.iff_sub_disjoint_union {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : InrInlConditionDisjointUnion Γ f) {a b : μ} {x} :
    x ∈ (evalEqZero Γ a b).1 ↔ x b = f (x a) := Sub.comap_submodule_iff_order_on_submodules.trans (h _)

theorem app_identity_disjoint_union_unit (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) :
    φ.app μ (evalEqZero Γ a b) = evalEqZero (φ.app _ Γ) a b := φ.app_comap _ Γ

def subSubmoduleSystem (M : SubmoduleSystem.{u} R) (r : R) : M.Sub (Unit ⊕ Unit) :=
  Sub.comap (selImpl R Sum.inr - r • selImpl R Sum.inl) (⊥ : M.Sub Unit)

theorem algebra_map_end (r : R) : InrInlConditionDisjointUnion (subSubmoduleSystem M r) (algebraMap R (Module.End R M.W) r) := fun x => by
  rw [subSubmoduleSystem, Sub.submodule_system_iff_arithmetic_action, arithmetic_action_identity_matrix_action_and_direct_sum_submodule, act_identity, arithmetic_action_identity_set_like, arithmetic_action_identity_set_like, Sub.coe_bot, Submodule.mem_bot,
    sub_eq_zero]
  exact ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

theorem app_identity_spec (φ : M.Hom N) (r : R) : φ.app _ (subSubmoduleSystem M r) = subSubmoduleSystem N r := by
  rw [subSubmoduleSystem, φ.app_comap, φ.app_eq_bot, subSubmoduleSystem]

def subUnit (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (evalEqZero Δ (0 : Fin 3) 1 ⊓ evalEqZero Γ 1 2).map (selImpl R (Sum.elim (fun _ => 0) fun _ => 2))

theorem InrInlConditionDisjointUnion.mul {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : InrInlConditionDisjointUnion Γ f) (hg : InrInlConditionDisjointUnion Δ g) :
    InrInlConditionDisjointUnion (subUnit Γ Δ) (f * g) := fun x => Sub.sel_iff.trans <| by
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact (hf.iff_sub_disjoint_union.1 h₂).trans (congrArg f (hg.iff_sub_disjoint_union.1 h₁))
  · intro hx
    refine ⟨![x (.inl ()), g (x (.inl ())), x (.inr ())], ⟨hg.iff_sub_disjoint_union.2 rfl, hf.iff_sub_disjoint_union.2 hx⟩, funext fun k => ?_⟩
    cases k <;> rfl

theorem app_identity_disjoint_union_measured_systems (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (subUnit Γ Δ) = subUnit (φ.app _ Γ) (φ.app _ Δ) := by
  rw [subUnit, φ.app_map, φ.app_identity, app_identity_disjoint_union_unit, app_identity_disjoint_union_unit, subUnit]

def subTrans (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (evalEqZero Γ (0 : Fin 3) 1 ⊓ evalEqZero Δ 0 2).map
    (Matrix.fromRows (selImpl R fun _ => 0) (selImpl R (fun _ => 1) + selImpl R fun _ => 2))

theorem InrInlConditionDisjointUnion.add {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : InrInlConditionDisjointUnion Γ f) (hg : InrInlConditionDisjointUnion Δ g) :
    InrInlConditionDisjointUnion (subTrans Γ Δ) (f + g) := fun x => Sub.spec_iff_top.trans <| by
  simp only [arithmetic_action_eq_elim, arithmetic_action_identity_submodule_system, arithmetic_action_identity_set_like]
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact congrArg₂ (· + ·) (hf.iff_sub_disjoint_union.1 h₁) (hg.iff_sub_disjoint_union.1 h₂)
  · intro hx
    refine ⟨![x (.inl ()), f (x (.inl ())), g (x (.inl ()))], ⟨hf.iff_sub_disjoint_union.2 rfl, hg.iff_sub_disjoint_union.2 rfl⟩,
      funext fun k => ?_⟩
    cases k
    exacts [rfl, hx.symm]

theorem app_identity_unit (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (subTrans Γ Δ) = subTrans (φ.app _ Γ) (φ.app _ Δ) := by
  rw [subTrans, φ.app_map, φ.app_identity, app_identity_disjoint_union_unit, app_identity_disjoint_union_unit, subTrans]

def subSelImpl (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) : M.Sub κ := (G ⊓ A.comap (selImpl R Sum.inl)).map (selImpl R Sum.inr)
def subComap (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) : M.Sub ι := (G ⊓ B.comap (selImpl R Sum.inr)).map (selImpl R Sum.inl)

section
variable {G : M.Sub (ι ⊕ κ)} {F : (ι → M.W) →ₗ[R] (κ → M.W)}
  (hG : ∀ x, x ∈ G.1 ↔ (fun k => x (.inr k)) = F fun i => x (.inl i))
include hG

theorem submodule_sub_eq (A : M.Sub ι) : (subSelImpl G A).1 = A.1.map F := Submodule.ext fun y => Sub.sel_iff.trans
  ⟨fun ⟨x, hx, e⟩ => ⟨_, Sub.comap_submodule_iff_order_on_submodules.1 hx.2, ((hG x).1 hx.1).symm.trans e⟩,
    fun ⟨x, hx, e⟩ => ⟨Sum.elim x y, ⟨(hG _).2 e.symm, Sub.comap_submodule_iff_order_on_submodules.2 hx⟩, rfl⟩⟩

theorem comap_identity_disjoint_union (B : M.Sub κ) : (subComap G B).1 = B.1.comap F :=
  Submodule.ext fun y => Sub.sel_iff.trans
    ⟨by rintro ⟨x, hx, rfl⟩
        exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem ((hG x).1 hx.1).symm (Sub.comap_submodule_iff_order_on_submodules.1 hx.2)),
      fun hy => ⟨Sum.elim y (F y), ⟨(hG _).2 rfl, Sub.comap_submodule_iff_order_on_submodules.2 hy⟩, rfl⟩⟩
end

theorem app_identity_h_app_eq_sub_eq (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) :
    φ.app κ (subSelImpl G A) = subSelImpl (φ.app _ G) (φ.app ι A) := by
  rw [subSelImpl, φ.app_map, φ.app_identity, φ.app_comap, subSelImpl]

theorem app_identity_comp_left_from_rows_theory (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) :
    φ.app ι (subComap G B) = subComap (φ.app _ G) (φ.app κ B) := by
  rw [subComap, φ.app_map, φ.app_identity, φ.app_comap, subComap]

def subMeasuredSystems (ι : Type) [Fintype ι] (Γ : M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ ι) :=
  Finset.univ.inf fun i => evalEqZero Γ (.inl i) (.inr i)

theorem InrInlConditionDisjointUnion.inr_iff_disjoint_union {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : InrInlConditionDisjointUnion Γ f) (x) :
    x ∈ (subMeasuredSystems ι Γ).1 ↔ (fun i => x (.inr i)) = f.compLeft ι fun i => x (.inl i) := by
  simp only [subMeasuredSystems, Sub.inf_identity, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, h.iff_sub_disjoint_union]
  exact funext_iff.symm

theorem app_identity_disjoint_union (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) : φ.app _ (subMeasuredSystems ι Γ) = subMeasuredSystems ι (φ.app _ Γ) := by
  simp only [subMeasuredSystems, φ.app_eq_inf, app_identity_disjoint_union_unit]

def subDisjointUnion (Γ : κ → ι → M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ κ) :=
  (Finset.univ.inf fun p : κ × ι => evalEqZero (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).map
    (Matrix.fromRows (selImpl R Sum.inl) (Matrix.fromCols 0 (selImpl R Prod.fst).transpose))

theorem inr_iff_measured_systems {Γ : κ → ι → M.Sub (Unit ⊕ Unit)} {f : κ → ι → M.W →ₗ[R] M.W}
    (h : ∀ k i, InrInlConditionDisjointUnion (Γ k i) (f k i)) (x) :
    x ∈ (subDisjointUnion Γ).1 ↔ ∀ k, x (.inr k) = ∑ i, f k i (x (.inl i)) := by
  have fibre : ∀ (z : κ × ι → M.W) k, arithmeticAction M.W (selImpl R Prod.fst).transpose z k = ∑ i, z (k, i) := fun z k => by
    classical
    simp [arithmetic_action_eq_sum, selImpl, Fintype.sum_prod_type_right]
  simp only [subDisjointUnion, Sub.spec_iff_top, Sub.inf_identity, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    (h _ _).iff_sub_disjoint_union, arithmetic_action_eq_elim, arithmetic_action_from_cols, arithmetic_action_eq_zero, zero_add, arithmetic_action_identity_set_like]
  constructor
  · rintro ⟨y, hy, rfl⟩ k
    exact (fibre _ k).trans (Finset.sum_congr rfl fun i _ => hy (k, i))
  · intro hx
    refine ⟨Sum.elim (fun i => x (.inl i)) fun p => f p.1 p.2 (x (.inl p.2)), fun _ => rfl, funext fun k => ?_⟩
    cases k with
    | inl i => rfl
    | inr k => exact (fibre _ k).trans (hx k).symm

theorem rec_distinct {A B : M.Sub Unit} (h : IsCompl A B) : ∃ (Γ : M.Sub (Unit ⊕ Unit)) (e : M.W →ₗ[R] M.W),
    InrInlConditionDisjointUnion Γ e ∧ ∀ w v, v = e w ↔ (fun _ => v) ∈ A.1 ∧ (fun _ => w - v) ∈ B.1 := by
  let Γ : M.Sub (Unit ⊕ Unit) := A.comap (selImpl R Sum.inr) ⊓ B.comap (selImpl R Sum.inl - selImpl R Sum.inr)
  have mem : ∀ x, x ∈ Γ.1 ↔ x ∘ Sum.inr ∈ A.1 ∧ x ∘ Sum.inl - x ∘ Sum.inr ∈ B.1 := fun x =>
    and_congr Sub.comap_submodule_iff_order_on_submodules (by rw [SetLike.mem_coe, Sub.submodule_system_iff_arithmetic_action, arithmetic_action_identity_matrix_action_and_direct_sum_submodule, arithmetic_action_identity_set_like, arithmetic_action_identity_set_like])
  have total : Γ.map (selImpl R Sum.inl) = ⊤ := top_unique fun y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h.sup_eq_top.ge hy)
    exact Sub.sel_iff.2 ⟨Sum.elim (a + b) a, (mem _).2 ⟨ha, by simpa using hb⟩, rfl⟩
  have single : Γ ⊓ Sub.comap (selImpl R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
    have left : x ∘ Sum.inl = 0 := Sub.comap_submodule_iff_order_on_submodules.1 hx.2
    obtain ⟨ha, hb⟩ := (mem x).1 hx.1
    have right : x ∘ Sum.inr = 0 := h.inf_eq_bot.le ⟨ha, by simpa [left] using hb⟩
    funext k
    cases k
    exacts [congrFun left _, congrFun right _]
  obtain ⟨e, he⟩ := exists_linear_map_proj total single
  exact ⟨Γ, e, he, fun w v => (he (Sum.elim (fun _ => w) fun _ => v)).symm.trans (mem _)⟩

end ArithmeticProofFramework.CompLeftFromRowsTheory
