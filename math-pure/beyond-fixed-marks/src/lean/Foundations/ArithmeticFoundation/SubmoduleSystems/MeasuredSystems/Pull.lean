-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.OrderOnSubmodules

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ElimCompMapPullTheory
open SubmoduleSystem Function Set
universe u v


variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {X : Type v} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem surjective_bound {t : Set X} (ht : t.Finite) : ∃ (n : ℕ) (w : Fin n → X), Injective w ∧ range w = t := by
  obtain ⟨n, w, hw⟩ := ht.fin_embedding
  exact ⟨n, w, w.injective, hw⟩

theorem aeval_aeval_eq_eval_eval {α β : Type} {x : α → X} {w : β → X} (h : range x ⊆ range w) : ∃ f : α → β, x = w ∘ f := by
  choose f hf using fun i => h (mem_range_self i)
  exact ⟨f, funext fun i => (hf i).symm⟩

theorem polynomial_ne_num (x : ι → X) (y : κ → X) :
    ∃ (n : ℕ) (w : Fin n → X) (f : ι → Fin n) (g : κ → Fin n), Injective w ∧ x = w ∘ f ∧ y = w ∘ g := by
  obtain ⟨n, w, hw, e⟩ := surjective_bound ((finite_range x).union (finite_range y))
  obtain ⟨f, hf⟩ := aeval_aeval_eq_eval_eval (x := x) (w := w) (e ▸ subset_union_left)
  obtain ⟨g, hg⟩ := aeval_aeval_eq_eval_eval (x := y) (w := w) (e ▸ subset_union_right)
  exact ⟨n, w, f, g, hw, hf, hg⟩

theorem comap_submodule_eq_s {f : ι → κ} (hf : Injective f) (S : M.Sub ι) : (S.comap (selImpl R f)).map (selImpl R f) = S := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.sel_iff.1 h
    exact Sub.comap_submodule_iff_order_on_submodules.1 hx
  · have e : extend f y 0 ∘ f = y := extend_comp hf y 0
    exact Sub.sel_iff.2 ⟨_, Sub.comap_submodule_iff_order_on_submodules.2 (e.symm ▸ h), e⟩

theorem comap_submodule_eq_sel_pull (f : ι → κ) (T : M.Sub (ι ⊕ μ)) :
    (T.comap (selImpl R (Sum.map f id))).map (selImpl R Sum.inl) = (T.map (selImpl R Sum.inl)).comap (selImpl R f) := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.sel_iff.1 h
    exact Sub.comap_submodule_iff_order_on_submodules.2 (Sub.sel_iff.2 ⟨_, Sub.comap_submodule_iff_order_on_submodules.1 hx, rfl⟩)
  · obtain ⟨x, hx, e⟩ := Sub.sel_iff.1 (Sub.comap_submodule_iff_order_on_submodules.1 h)
    refine Sub.sel_iff.2 ⟨Sum.elim y (x ∘ Sum.inr), Sub.comap_submodule_iff_order_on_submodules.2 ?_, rfl⟩
    convert hx using 1
    funext k
    cases k with
    | inl i => exact (congrFun e i).symm
    | inr j => rfl

theorem inf_inf_comm (c : M.RealZMODCondition) {S T S' T' : M.Sub ι} (h : c.le S T) (h' : c.le S' T') : c.le (S ⊓ S') (T ⊓ T') := by
  refine c.trans (c.inf S' h) ?_
  rw [inf_comm T S', inf_comm T T']
  exact c.inf T h'

def pull {α : Type} (x : α → X) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (LinearMap.funLeft R M.W x)

theorem frame_iff {α : Type} {x : α → X} {S : M.Sub α} {ω : X → M.W} : ω ∈ pull x S ↔ ω ∘ x ∈ S.1 := Iff.rfl

theorem pull_identity_measured_systems (z : κ → X) (f : ι → κ) (S : M.Sub ι) : pull (z ∘ f) S = pull z (S.comap (selImpl R f)) :=
  Submodule.ext fun _ => by rw [frame_iff, frame_iff, Sub.comap_submodule_iff_order_on_submodules]; rfl

theorem pull_identity_pull (x : ι → X) (S T : M.Sub ι) : pull x (S ⊓ T) = pull x S ⊓ pull x T := rfl

theorem s_le_t_pull {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : pull z S ≤ pull z T) : S ≤ T := by
  intro y hy
  have e : extend z y 0 ∘ z = y := extend_comp hz y 0
  have := frame_iff.1 (h (frame_iff.2 (e.symm ▸ hy)))
  rwa [e] at this

def SubringPull (M : SubmoduleSystem.{u} R) (s : Set X) (A : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S : M.Sub ι), range x ⊆ s ∧ A = pull x S

theorem subring_pull {s : Set X} {x : ι → X} (h : range x ⊆ s) (S : M.Sub ι) : SubringPull M s (pull x S) :=
  ⟨ι, inferInstance, x, S, h, rfl⟩

theorem SubringPull.mono {s t : Set X} {A} (h : SubringPull M s A) (hst : s ⊆ t) : SubringPull M t A := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := h
  exact subring_pull (hx.trans hst) S

theorem subring_top (s : Set X) : SubringPull M s ⊤ := ⟨Empty, inferInstance, Empty.elim, ⊤, fun _ ⟨e, _⟩ => e.elim, rfl⟩

theorem SubringPull.degree_of_le_n {s : Set X} {A B} (hA : SubringPull M s A) (hB : SubringPull M s B) : SubringPull M s (A ⊓ B) := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := hA
  obtain ⟨κ, _, y, T, hy, rfl⟩ := hB
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim x y, S.directSum T, by simp [hx, hy], rfl⟩

theorem subring_inf {J : Type*} {s : Set X} (G : Finset J) {A : J → Submodule R (X → M.W)}
    (h : ∀ j ∈ G, SubringPull M s (A j)) : SubringPull M s (G.inf A) :=
  Finset.inf_induction (subring_top s) (fun _ a _ b => a.degree_of_le_n b) h

def Le (c : M.RealZMODCondition) (A B : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S T : M.Sub ι), A ≤ pull x S ∧ c.le S T ∧ pull x T ≤ B

variable {c : M.RealZMODCondition} {A B C : Submodule R (X → M.W)}

theorem pull_in_proof_expand_condition (x : ι → X) {S T : M.Sub ι} (h : c.le S T) : Le c (pull x S) (pull x T) :=
  ⟨ι, _, x, S, T, le_rfl, h, le_rfl⟩

theorem Le.rel_bound_split (h : Le c B C) (hAB : A ≤ B) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, hAB.trans h₁, h₂, h₃⟩

theorem Le.pull_in_proof (h : Le c A B) (hBC : B ≤ C) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, h₁, h₂, h₃.trans hBC⟩

theorem SubringPull.pull_of_le {s : Set X} (h : SubringPull M s A) : Le c A A := by
  obtain ⟨ι, _, x, S, -, rfl⟩ := h
  exact pull_in_proof_expand_condition x (c.of_le le_rfl)

theorem subring_top_univ : Le c A ⊤ := (subring_top univ).pull_of_le.rel_bound_split le_top

theorem Le.trans (h : Le c A B) (h' : Le c B C) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := polynomial_ne_num x y
  simp only [pull_identity_measured_systems] at h₁ h₃ h₁' h₃'
  have mid := c.of_le (s_le_t_pull hw (h₃.trans h₁'))
  exact ⟨_, _, w, _, _, h₁, c.trans (c.comap _ h₂) (c.trans mid (c.comap _ h₂')), h₃'⟩

theorem Le.degree_of_le_n (h : Le c A B) (h' : Le c A C) : Le c A (B ⊓ C) := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, -, rfl, rfl⟩ := polynomial_ne_num x y
  simp only [pull_identity_measured_systems] at h₁ h₃ h₁' h₃'
  exact ((pull_in_proof_expand_condition w (inf_inf_comm c (c.comap _ h₂) (c.comap _ h₂'))).rel_bound_split (le_inf h₁ h₁')).pull_in_proof
    (inf_le_inf h₃ h₃')

theorem Le.congr {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : Le c (pull z S) (pull z T)) : c.le S T := by
  obtain ⟨κ, _, y, S', T', h₁, h₂, h₃⟩ := h
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := polynomial_ne_num z y
  simp only [pull_identity_measured_systems] at h₁ h₃
  have h := c.trans (c.of_le (s_le_t_pull hw h₁)) (c.trans (c.comap _ h₂) (c.of_le (s_le_t_pull hw h₃)))
  simpa only [comap_submodule_eq_s hz.of_comp] using c.map (selImpl R f) h

theorem Le.elim {s : Set X} (hC : SubringPull M s C) (hA : SubringPull M s A) {x : ι → X} (hx : range x ⊆ s) {y : μ → X}
    (hy : Injective y) (hysImpl : ∀ j, y j ∉ s) {T : M.Sub (ι ⊕ μ)} (h : Le c (C ⊓ pull (Sum.elim x y) T) A) :
    Le c (C ⊓ pull x (T.map (selImpl R Sum.inl))) A := by
  obtain ⟨α, _, a, C', ha, rfl⟩ := hC
  obtain ⟨β, _, b, A', hb, rfl⟩ := hA
  obtain ⟨n, w, hw, e⟩ := surjective_bound (((finite_range a).union (finite_range b)).union (finite_range x))
  have hws : range w ⊆ s := e ▸ union_subset (union_subset ha hb) hx
  obtain ⟨fa, rfl⟩ := aeval_aeval_eq_eval_eval (x := a) (w := w) (e ▸ subset_union_left.trans subset_union_left)
  obtain ⟨fb, rfl⟩ := aeval_aeval_eq_eval_eval (x := b) (w := w) (e ▸ subset_union_right.trans subset_union_left)
  obtain ⟨f, rfl⟩ := aeval_aeval_eq_eval_eval (x := x) (w := w) (e ▸ subset_union_right)
  have hwy : Injective (Sum.elim w y) := hw.sumElim hy fun i j h => hysImpl j (hws ⟨i, h⟩)
  have e₁ : ∀ S : M.Sub (Fin n), pull w S = pull (Sum.elim w y) (S.comap (selImpl R Sum.inl)) := fun S =>
    pull_identity_measured_systems (Sum.elim w y) Sum.inl S
  have e₂ : Sum.elim (w ∘ f) y = Sum.elim w y ∘ Sum.map f id := by rw [Sum.elim_comp_map]; rfl
  rw [e₂] at h
  simp only [pull_identity_measured_systems] at h ⊢
  rw [e₁, e₁, ← pull_identity_pull] at h
  have h' := c.map (selImpl R Sum.inl) (h.congr hwy)
  rw [comap_submodule_eq_s Sum.inl_injective, inf_comm, Sub.map_inf_comap, comap_submodule_eq_sel_pull, inf_comm] at h'
  exact pull_in_proof_expand_condition w h'

def ev (M : SubmoduleSystem.{u} R) {α : Type} (v : α → X →₀ R) : (X → M.W) →ₗ[R] (α → M.W) where
  toFun ω i := Finsupp.linearCombination R ω (v i)
  map_add' ω ω' := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]
  map_smul' r ω := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, smul_comm r]

theorem dep_identity_pull {α : Type} (v : α → X →₀ R) (ω : X → M.W) (i : α) :
    ev M v ω i = Finsupp.linearCombination R ω (v i) := rfl

def liftPull (R : Type) [CommRing R] {α : Type} (x : α → X) : α → X →₀ R := fun i => Finsupp.single (x i) 1

theorem lift_identity_pull {α : Type} (x : α → X) (ω : X → M.W) : ev M (liftPull R x) ω = ω ∘ x := by
  funext i; simp [dep_identity_pull, liftPull]

theorem arithmetic_action_identity_pull (t : Matrix κ ι R) (v : ι → X →₀ R) (ω : X → M.W) :
    ev M (arithmeticAction (X →₀ R) t v) ω = arithmeticAction M.W t (ev M v ω) := by
  funext k; simp [dep_identity_pull, arithmetic_action_eq_sum]

theorem add_identity_pull {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v + v') ω = ev M v ω + ev M v' ω := by
  funext i; simp [dep_identity_pull]

theorem eval_identity_exists_lift {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v - v') ω = ev M v ω - ev M v' ω := by
  funext i; simp [dep_identity_pull]

theorem mv_polynomial_identity_pull {α : Type} (r : R) (v : α → X →₀ R) (ω : X → M.W) : ev M (r • v) ω = r • ev M v ω := by
  funext i; simp [dep_identity_pull]

theorem dep_eq_constant_coeff {α : Type} (ω : X → M.W) : ev M (0 : α → X →₀ R) ω = 0 := by
  funext i; simp [dep_identity_pull]

theorem is_unit_eq_finsupp (v : ι → X →₀ R) :
    ∃ (n : ℕ) (x : Fin n → X) (V : Matrix ι (Fin n) R), v = arithmeticAction (X →₀ R) V (liftPull R x) := by
  classical
  obtain ⟨n, x, hx, e⟩ := surjective_bound (finite_iUnion fun i => (v i).support.finite_toSet)
  refine ⟨n, x, Matrix.of fun i k => v i (x k), funext fun i => Finsupp.ext fun a => ?_⟩
  simp only [arithmetic_action_eq_sum, liftPull, Matrix.of_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases ha : a ∈ range x
  · obtain ⟨k, rfl⟩ := ha
    simp [hx.eq_iff]
  · have h0 : v i a = 0 := by
      by_contra h
      exact ha (e ▸ mem_iUnion.2 ⟨i, Finsupp.mem_support_iff.2 h⟩)
    have : ∀ k, x k ≠ a := fun k h => ha ⟨k, h⟩
    simp [h0, this, fun k => Ne.symm (this k)]

def intermediateFieldGt {α : Type} (v : α → X →₀ R) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (ev M v)

theorem iff_inter_identity_inter_self {α : Type} {v : α → X →₀ R} {S : M.Sub α} {ω : X → M.W} : ω ∈ intermediateFieldGt v S ↔ ev M v ω ∈ S.1 := Iff.rfl

theorem lift_eq_pull {α : Type} (x : α → X) (S : M.Sub α) : intermediateFieldGt (liftPull R x) S = pull x S :=
  Submodule.ext fun ω => by rw [iff_inter_identity_inter_self, lift_identity_pull, frame_iff]

theorem arithmetic_action_eq_comap_submodule (t : Matrix κ ι R) (v : ι → X →₀ R) (S : M.Sub κ) :
    intermediateFieldGt (arithmeticAction (X →₀ R) t v) S = intermediateFieldGt v (S.comap t) :=
  Submodule.ext fun ω => by rw [iff_inter_identity_inter_self, arithmetic_action_identity_pull, iff_inter_identity_inter_self, Sub.submodule_system_iff_arithmetic_action]

theorem pull_comap (v : ι → X →₀ R) {S T : M.Sub ι} (h : c.le S T) : Le c (intermediateFieldGt v S) (intermediateFieldGt v T) := by
  obtain ⟨n, x, V, rfl⟩ := is_unit_eq_finsupp v
  rw [arithmetic_action_eq_comap_submodule, arithmetic_action_eq_comap_submodule, lift_eq_pull, lift_eq_pull]
  exact pull_in_proof_expand_condition x (c.comap V h)

end ArithmeticProofFramework.ElimCompMapPullTheory
