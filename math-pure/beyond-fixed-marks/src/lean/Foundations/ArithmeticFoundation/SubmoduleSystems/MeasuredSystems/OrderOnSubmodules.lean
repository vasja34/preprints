-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.SystemsOfSubmodules

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u


namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M N P : SubmoduleSystem.{u} R} {ι κ μ J : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]

namespace Sub
omit [Fintype ι] in
@[ext] theorem ext {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem iff_iff_const {A B : M.Sub ι} : A ≤ B ↔ A.1 ≤ B.1 := Iff.rfl
@[simp] theorem sub_matrix_eq (A B : M.Sub ι) : (A ⊓ B).1 = A.1 ⊓ B.1 := rfl
@[simp] theorem coe_sup_subspace (A B : M.Sub ι) : (A ⊔ B).1 = A.1 ⊔ B.1 := rfl
@[simp] theorem sub_eq_top_order_on_submodules_measured_systems : (⊤ : M.Sub ι).1 = ⊤ := rfl
@[simp] theorem coe_bot : (⊥ : M.Sub ι).1 = ⊥ := rfl
@[simp] theorem coe_map_subspace (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).1 = A.1.map (arithmeticAction M.W t) := rfl
@[simp] theorem comap_submodule_eq_comap (t : Matrix κ ι R) (B : M.Sub κ) : (B.comap t).1 = B.1.comap (arithmeticAction M.W t) := rfl
theorem spec_iff_top {t : Matrix κ ι R} {A : M.Sub ι} {y} : y ∈ (A.map t).1 ↔ ∃ x ∈ A.1, arithmeticAction M.W t x = y := Iff.rfl
theorem submodule_system_iff_arithmetic_action {t : Matrix κ ι R} {B : M.Sub κ} {x} : x ∈ (B.comap t).1 ↔ arithmeticAction M.W t x ∈ B.1 := Iff.rfl
theorem direct_sum_submodules_iff_inl {A : M.Sub ι} {B : M.Sub κ} {x} :
    x ∈ (A.directSum B).1 ↔ (fun i => x (.inl i)) ∈ A.1 ∧ (fun k => x (.inr k)) ∈ B.1 := Iff.rfl
theorem submodule_system_iff {A : J → M.Sub ι} {x} : x ∈ (Sub.pi A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 :=
  Submodule.mem_iInf _
theorem aeval_mem_submodule_fix_sub {U : M.Sub Unit} {x} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ : Unit => x i) ∈ U.1 :=
  Submodule.mem_iInf _
theorem scalar_column_image_iff {v : ι → R} {U : M.Sub Unit} {x} :
    x ∈ (U.columnImage v).1 ↔ ∃ w : M.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun i => by simp [arithmetic_action_eq_sum]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, funext fun i => by simp [arithmetic_action_eq_sum]⟩
instance : IsModularLattice (M.Sub ι) := ⟨fun {x} y {z} h => sup_inf_le_assoc_of_le (x := x.1) y.1 (z := z.1) h⟩
theorem sup_identity_order_on_submodules (s : Finset J) (A : J → M.Sub ι) : (s.sup A).1 = s.sup fun j => (A j).1 :=
  Finset.apply_sup_eq_sup_comp (fun A : M.Sub ι => A.1) (fun _ _ => rfl) rfl
theorem inf_identity (s : Finset J) (A : J → M.Sub ι) : (s.inf A).1 = s.inf fun j => (A j).1 :=
  Finset.apply_inf_eq_inf_comp (fun A : M.Sub ι => A.1) (fun _ _ => rfl) rfl

theorem galois_connection_sub_order_on_submodules (t : Matrix κ ι R) : GaloisConnection (Sub.map (M := M) t) (Sub.comap t) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem comap_submodule_iff {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} : A.map t ≤ B ↔ A ≤ B.comap t :=
  galois_connection_sub_order_on_submodules t A B
theorem mono_identity (t : Matrix κ ι R) {A B : M.Sub ι} (h : A ≤ B) : A.map t ≤ B.map t :=
  (galois_connection_sub_order_on_submodules t).monotone_l h
theorem monotone_setoid (t : Matrix κ ι R) {A B : M.Sub κ} (h : A ≤ B) : A.comap t ≤ B.comap t :=
  (galois_connection_sub_order_on_submodules t).monotone_u h
theorem sub_direct_sum_submodules (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊔ B).map t = A.map t ⊔ B.map t := (galois_connection_sub_order_on_submodules t).l_sup
theorem comap_submodule_identity_order_on_submodules (t : Matrix κ ι R) (A B : M.Sub κ) : (A ⊓ B).comap t = A.comap t ⊓ B.comap t :=
  (galois_connection_sub_order_on_submodules t).u_inf
@[simp] theorem sub_eq_bot_submodule_system (t : Matrix κ ι R) : (⊥ : M.Sub ι).map t = ⊥ := (galois_connection_sub_order_on_submodules t).l_bot
@[simp] theorem comap_top_subspace (t : Matrix κ ι R) : (⊤ : M.Sub κ).comap t = ⊤ := (galois_connection_sub_order_on_submodules t).u_top
theorem h_identity (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) :=
  Subtype.ext <| by simp [arithmetic_action_identity_measured_systems, Submodule.map_comp]
theorem comap_eq_v (s : Matrix μ κ R) (t : Matrix κ ι R) (C : M.Sub μ) : (C.comap s).comap t = C.comap (s * t) :=
  Subtype.ext <| by simp [arithmetic_action_identity_measured_systems, Submodule.comap_comp]
@[simp] theorem matrix_eq_s [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := Subtype.ext <| by simp
@[simp] theorem comap_one [DecidableEq ι] (A : M.Sub ι) : A.comap (1 : Matrix ι ι R) = A := Subtype.ext <| by simp
@[simp] theorem matrix_eq_bot (A : M.Sub ι) : A.map (0 : Matrix κ ι R) = ⊥ := Subtype.ext <| by simp
@[simp] theorem comap_submodule_eq_top (B : M.Sub κ) : B.comap (0 : Matrix κ ι R) = ⊤ := Subtype.ext <| by simp
theorem map_inf_comap (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) : (A ⊓ B.comap t).map t = A.map t ⊓ B :=
  Subtype.ext Submodule.map_inf_eq_map_inf_comap.symm
theorem comap_submodule_eq_sub (t : Matrix κ ι R) (B : M.Sub κ) : (B.comap t).map t = (⊤ : M.Sub ι).map t ⊓ B := by
  rw [← map_inf_comap, top_inf_eq]
theorem algebra_map_eq_i (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).comap t = A ⊔ (⊥ : M.Sub κ).comap t :=
  Subtype.ext (Submodule.comap_map_eq _ _)
theorem comap_submodule_identity [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (h' : s * t = 1) (A : M.Sub ι) : A.map t = A.comap s := by
  refine le_antisymm (comap_submodule_iff.2 ?_) ?_
  · rw [comap_eq_v, h', comap_one]
  · intro y hy
    exact ⟨_, hy, by rw [arithmetic_action_identity_comm, h, arithmetic_action_eq_eval]⟩
theorem comap_submodule_iff_order_on_submodules {f : κ → ι} {B : M.Sub κ} {x} : x ∈ (B.comap (selImpl R f)).1 ↔ x ∘ f ∈ B.1 := by
  rw [submodule_system_iff_arithmetic_action, arithmetic_action_identity_set_like]
theorem sel_iff {f : κ → ι} {A : M.Sub ι} {y} : y ∈ (A.map (selImpl R f)).1 ↔ ∃ x ∈ A.1, x ∘ f = y := by
  simp only [spec_iff_top, arithmetic_action_identity_set_like]
theorem direct_sum_submodules_eq_comap (A : M.Sub ι) (B : M.Sub κ) : A.directSum B = A.comap (selImpl R Sum.inl) ⊓ B.comap (selImpl R Sum.inr) :=
  Sub.ext fun _ => direct_sum_submodules_iff_inl.trans (and_congr comap_submodule_iff_order_on_submodules.symm comap_submodule_iff_order_on_submodules.symm)
theorem sub_eq_univ (A : J → M.Sub ι) : Sub.pi A = Finset.univ.inf fun j => (A j).comap (selImpl R fun i => (i, j)) :=
  Sub.ext fun x => by
    simp only [submodule_system_iff, inf_identity, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, comap_submodule_iff_order_on_submodules]
    rfl
theorem pow_eq_enn_real (U : M.Sub Unit) : U.pow ι = Finset.univ.inf fun i => U.comap (selImpl R fun _ : Unit => i) :=
  Sub.ext fun x => by
    simp only [aeval_mem_submodule_fix_sub, inf_identity, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, comap_submodule_iff_order_on_submodules]
    rfl
theorem direct_sum_submodules_bound {A A' : M.Sub ι} {B B' : M.Sub κ} (h : A ≤ A') (h' : B ≤ B') : A.directSum B ≤ A'.directSum B' :=
  fun _ hx => ⟨h hx.1, h' hx.2⟩
theorem sub_bound_order_on_submodules {A B : J → M.Sub ι} (h : ∀ j, A j ≤ B j) : Sub.pi A ≤ Sub.pi B :=
  fun _ hx => submodule_system_iff.2 fun j => h j (submodule_system_iff.1 hx j)
theorem span_bound_left {U V : M.Sub Unit} (h : U ≤ V) : U.pow ι ≤ V.pow ι :=
  fun _ hx => aeval_mem_submodule_fix_sub.2 fun j => h (aeval_mem_submodule_fix_sub.1 hx j)
theorem scalar_column_image_inclusion (v : ι → R) {U V : M.Sub Unit} (h : U ≤ V) : U.columnImage v ≤ V.columnImage v := mono_identity _ h
@[simp] theorem sub_eq_top_order_on_submodules : (⊤ : M.Sub ι).directSum (⊤ : M.Sub κ) = ⊤ := by simp [direct_sum_submodules_eq_comap]
@[simp] theorem sub_eq_top_image : Sub.pi (fun _ : J => (⊤ : M.Sub ι)) = ⊤ := top_unique fun _ _ => submodule_system_iff.2 fun _ => trivial
@[simp] theorem sub_eq_top_left : (⊤ : M.Sub Unit).pow ι = ⊤ := top_unique fun _ _ => aeval_mem_submodule_fix_sub.2 fun _ => trivial
@[simp] theorem sub_eq_bot_measured_systems : (⊥ : M.Sub ι).directSum (⊥ : M.Sub κ) = ⊥ := bot_unique fun x hx => by
  funext k; cases k with
  | inl i => exact congrFun (show x ∘ Sum.inl = 0 from hx.1) i
  | inr i => exact congrFun (show x ∘ Sum.inr = 0 from hx.2) i
@[simp] theorem sub_eq_bot_order_on_submodules : Sub.pi (fun _ : J => (⊥ : M.Sub ι)) = ⊥ := bot_unique fun x hx => by
  funext p; exact congrFun (show (fun i => x (i, p.2)) = 0 from submodule_system_iff.1 hx p.2) p.1
@[simp] theorem sub_eq_bot_exacts : (⊥ : M.Sub Unit).pow ι = ⊥ := bot_unique fun x hx => by
  funext i; exact congrFun (show (fun _ : Unit => x i) = 0 from aeval_mem_submodule_fix_sub.1 hx i) ()
theorem direct_sum_submodules_identity_order_on_submodules (A A' : M.Sub ι) (B B' : M.Sub κ) : A.directSum B ⊓ A'.directSum B' = (A ⊓ A').directSum (B ⊓ B') := by
  simp only [direct_sum_submodules_eq_comap, comap_submodule_identity_order_on_submodules]; ac_rfl
theorem sub_identity_det_eq_from_cols (A B : J → M.Sub ι) : (Sub.pi fun j => A j ⊓ B j) = Sub.pi A ⊓ Sub.pi B :=
  Sub.ext fun x => by simp only [sub_matrix_eq, Submodule.mem_inf, submodule_system_iff, forall_and]
theorem sub_submodule_eq (U V : M.Sub Unit) : (U ⊓ V).pow ι = U.pow ι ⊓ V.pow ι :=
  Sub.ext fun x => by simp only [sub_matrix_eq, Submodule.mem_inf, aeval_mem_submodule_fix_sub, forall_and]
theorem sub_identity_order_on_submodules (A B : J → M.Sub ι) : (Sub.pi fun j => A j ⊔ B j) = Sub.pi A ⊔ Sub.pi B := by
  refine le_antisymm (fun x hx => ?_) (sup_le (sub_bound_order_on_submodules fun _ => le_sup_left) (sub_bound_order_on_submodules fun _ => le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (submodule_system_iff.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2 p.1, submodule_system_iff.2 ha, fun p => b p.2 p.1, submodule_system_iff.2 hb,
    funext fun p => congrFun (e p.2) p.1⟩
theorem le_antisymm_sup_le_eq (U V : M.Sub Unit) : (U ⊔ V).pow ι = U.pow ι ⊔ V.pow ι := by
  refine le_antisymm (fun x hx => ?_) (sup_le (span_bound_left le_sup_left) (span_bound_left le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (aeval_mem_submodule_fix_sub.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun i => a i (), aeval_mem_submodule_fix_sub.2 ha, fun i => b i (), aeval_mem_submodule_fix_sub.2 hb,
    funext fun i => congrFun (e i) ()⟩
theorem direct_sum_submodules_identity_measured_systems (A A' : M.Sub ι) (B B' : M.Sub κ) : (A ⊔ A').directSum (B ⊔ B') = A.directSum B ⊔ A'.directSum B' := by
  refine le_antisymm (fun x hx => ?_)
    (sup_le (direct_sum_submodules_bound le_sup_left le_sup_left) (direct_sum_submodules_bound le_sup_right le_sup_right))
  obtain ⟨a, ha, a', ha', e⟩ := Submodule.mem_sup.1 hx.1
  obtain ⟨b, hb, b', hb', e'⟩ := Submodule.mem_sup.1 hx.2
  refine Submodule.mem_sup.2 ⟨Sum.elim a b, ⟨ha, hb⟩, Sum.elim a' b', ⟨ha', hb'⟩, funext fun k => ?_⟩
  cases k with
  | inl i => exact congrFun e i
  | inr i => exact congrFun e' i
theorem scalar_column_image_identity_order_on_submodules (t : Matrix κ ι R) (v : ι → R) (U : M.Sub Unit) : (U.columnImage v).map t = U.columnImage (t.mulVec v) := by
  rw [columnImage, h_identity]; rfl
end Sub

namespace Hom
@[ext] theorem ext {φ ψ : M.Hom N} (h : ∀ ι [Fintype ι] A, φ.app ι A = ψ.app ι A) : φ = ψ := by
  cases φ; cases ψ
  congr
  funext ι _
  exact BoundedLatticeHom.ext (h ι)
protected def idImpl (M : SubmoduleSystem.{u} R) : M.Hom M := ⟨fun _ _ => BoundedLatticeHom.id _, fun _ _ => rfl, fun _ _ => rfl⟩
def comp (ψ : N.Hom P) (φ : M.Hom N) : M.Hom P where
  app ι _ := (ψ.app ι).comp (φ.app ι)
  app_map t A := by simp only [BoundedLatticeHom.comp_apply, φ.app_map, ψ.app_map]
  app_comap t A := by simp only [BoundedLatticeHom.comp_apply, φ.app_comap, ψ.app_comap]
@[simp] theorem app_eq_a (A : M.Sub ι) : (Hom.idImpl M).app ι A = A := rfl
@[simp] theorem app_identity_order_on_submodules (ψ : N.Hom P) (φ : M.Hom N) (A : M.Sub ι) : (ψ.comp φ).app ι A = ψ.app ι (φ.app ι A) := rfl
variable (φ : M.Hom N)
@[simp] theorem app_identity (A B : M.Sub ι) : φ.app ι (A ⊓ B) = φ.app ι A ⊓ φ.app ι B := InfHomClass.map_inf _ A B
@[simp] theorem app_sup (A B : M.Sub ι) : φ.app ι (A ⊔ B) = φ.app ι A ⊔ φ.app ι B := SupHomClass.map_sup _ A B
@[simp] theorem app_eq_top : φ.app ι ⊤ = ⊤ := (φ.app ι).map_top'
@[simp] theorem app_eq_bot : φ.app ι ⊥ = ⊥ := (φ.app ι).map_bot'
theorem app_eq_sup (s : Finset J) (A : J → M.Sub ι) : φ.app ι (s.sup A) = s.sup fun j => φ.app ι (A j) :=
  map_finset_sup _ s A
theorem app_eq_inf (s : Finset J) (A : J → M.Sub ι) : φ.app ι (s.inf A) = s.inf fun j => φ.app ι (A j) :=
  map_finset_inf _ s A
theorem mono {A B : M.Sub ι} (h : A ≤ B) : φ.app ι A ≤ φ.app ι B := OrderHomClass.mono _ h
theorem app_direct_sum (A : M.Sub ι) (B : M.Sub κ) : φ.app _ (A.directSum B) = (φ.app ι A).directSum (φ.app κ B) := by
  simp only [Sub.direct_sum_submodules_eq_comap, app_identity, φ.app_comap]
theorem app_eq_sub (A : J → M.Sub ι) : φ.app _ (Sub.pi A) = Sub.pi fun j => φ.app ι (A j) := by
  simp only [Sub.sub_eq_univ, map_finset_inf, Function.comp_def, φ.app_comap]
theorem app_identity_measured_systems (U : M.Sub Unit) : φ.app ι (U.pow ι) = (φ.app Unit U).pow ι := by
  simp only [Sub.pow_eq_enn_real, map_finset_inf, Function.comp_def, φ.app_comap]
theorem app_column_image (v : ι → R) (U : M.Sub Unit) : φ.app ι (U.columnImage v) = (φ.app Unit U).columnImage v := φ.app_map _ U
theorem matrix_ne_nat_abs {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, GeneratedBy 𝒱 Unit (φ.app Unit U))
    {A : M.Sub ι} (hA : GeneratedBy 𝒰 ι A) : GeneratedBy 𝒱 ι (φ.app ι A) := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [app_eq_bot]; exact .bot _
  | inf _ _ a b => rw [app_identity]; exact a.inf b
  | sup _ _ a b => rw [app_sup]; exact a.sup b
  | map t _ a => rw [φ.app_map]; exact a.map t
  | comap t _ a => rw [φ.app_comap]; exact a.comap t
theorem app_identity_real_valued_lattice {ψ : M.Hom N} {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U)
    {A : M.Sub ι} (hA : GeneratedBy 𝒰 ι A) : φ.app ι A = ψ.app ι A := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [app_eq_bot, app_eq_bot]
  | inf _ _ a b => rw [app_identity, app_identity, a, b]
  | sup _ _ a b => rw [app_sup, app_sup, a, b]
  | map t _ a => rw [φ.app_map, ψ.app_map, a]
  | comap t _ a => rw [φ.app_comap, ψ.app_comap, a]
end Hom

namespace GeneratedBy
variable {𝒰 : Set (M.Sub Unit)}
theorem top (ι : Type) [Fintype ι] : GeneratedBy 𝒰 ι ⊤ := by
  simpa using (GeneratedBy.bot (𝒰 := 𝒰) ι).comap (0 : Matrix ι ι R)
theorem subring_mem_sup (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, GeneratedBy 𝒰 ι (A j)) : GeneratedBy 𝒰 ι (s.sup A) :=
  Finset.sup_induction (.bot ι) (fun _ a _ b => a.sup b) h
theorem inf_gt_pow (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, GeneratedBy 𝒰 ι (A j)) : GeneratedBy 𝒰 ι (s.inf A) :=
  Finset.inf_induction (.top ι) (fun _ a _ b => a.inf b) h
theorem specialize_direct_sum {A : M.Sub ι} {B : M.Sub κ} (a : GeneratedBy 𝒰 ι A) (b : GeneratedBy 𝒰 κ B) : GeneratedBy 𝒰 _ (A.directSum B) := by
  rw [Sub.direct_sum_submodules_eq_comap]; exact (a.comap _).inf (b.comap _)
theorem product_submodules {A : J → M.Sub ι} (h : ∀ j, GeneratedBy 𝒰 ι (A j)) : GeneratedBy 𝒰 _ (Sub.pi A) := by
  rw [Sub.sub_eq_univ]; exact inf_gt_pow _ fun j _ => (h j).comap _
theorem mono {𝒱 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, GeneratedBy 𝒱 Unit U) {A : M.Sub ι} (hA : GeneratedBy 𝒰 ι A) : GeneratedBy 𝒱 ι A :=
  (Hom.idImpl M).matrix_ne_nat_abs h hA
end GeneratedBy

namespace Action
variable {G : Type} [Group G] (a : Action G M)
@[simp] theorem app_eq_s (g : G) (A : M.Sub ι) : (a.hom g⁻¹).app ι ((a.hom g).app ι A) = A := by
  rw [← a.mul, inv_mul_cancel, a.one]
@[simp] theorem app_eq_s_closed_submodule_system_action (g : G) (A : M.Sub ι) : (a.hom g).app ι ((a.hom g⁻¹).app ι A) = A := by
  rw [← a.mul, mul_inv_cancel, a.one]
def subOrderOnSubmodules (g : G) (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub ι where
  toFun := (a.hom g).app ι
  invFun := (a.hom g⁻¹).app ι
  left_inv := a.app_eq_s g
  right_inv := a.app_eq_s_closed_submodule_system_action g
  map_rel_iff' := ⟨fun h => by simpa using (a.hom g⁻¹).mono h, (a.hom g).mono⟩
@[simp] theorem app_identity_order_on_submodules_measured_systems (g : G) (A : M.Sub ι) : a.subOrderOnSubmodules g ι A = (a.hom g).app ι A := rfl
def comapSubmodule {H : Type} [Group H] (f : H →* G) : Action H M where
  hom h := a.hom (f h)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
end Action
end SubmoduleSystem

end ArithmeticProofFramework
