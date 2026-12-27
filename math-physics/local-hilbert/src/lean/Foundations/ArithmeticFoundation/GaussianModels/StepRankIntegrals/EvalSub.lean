-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.HSInf

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub

variable {R : Type} [CommRing R] {A B ι κ : Type} [Fintype ι] [Fintype κ]

private theorem SubmoduleEval.sub_eq_eval_eval_sub (f : A → B) (w : SubmoduleEval R A ι) :
    ∃ w' : SubmoduleEval R B ι, ∀ (M : SubmoduleSystem.{u} R) (U : B → M.Sub Unit), w'.eval U = w.eval fun a => U (f a) := by
  induction w with
  | gen a => exact ⟨.gen (f a), fun _ _ => rfl⟩
  | bot ι => exact ⟨.bot ι, fun _ _ => rfl⟩
  | inf _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.inf w', fun M U => congrArg₂ (· ⊓ ·) (hw M U) (hw' M U)⟩
  | sup _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.sup w', fun M U => congrArg₂ (· ⊔ ·) (hw M U) (hw' M U)⟩
  | map t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.map t, fun M U => congrArg (Sub.map t) (hw M U)⟩
  | comap t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.comap t, fun M U => congrArg (Sub.comap t) (hw M U)⟩

private theorem SubmoduleEval.sub_identity_eval_sub (w : SubmoduleEval R A ι) (κ : Type) [Fintype κ] : ∃ w' : SubmoduleEval R A (ι × κ),
    ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), w'.eval U = Sub.pi fun _ : κ => w.eval U := by
  have key : ∀ s : Finset κ, ∃ w' : SubmoduleEval R A (ι × κ), ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit),
      w'.eval U = s.inf fun k => (w.eval U).comap (selImpl R fun i => (i, k)) := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact ⟨(SubmoduleEval.bot Unit).comap 0, fun _ _ => comap_submodule_eq_top _⟩
    | cons k s _ ih =>
      obtain ⟨w', hw'⟩ := ih
      exact ⟨(w.comap (selImpl R fun i => (i, k))).inf w', fun M U => by rw [Finset.inf_cons, ← hw']; rfl⟩
  simpa only [sub_eq_univ] using key Finset.univ

private theorem SubmoduleEval.sub_eq_eval_step_rank_integrals (w : SubmoduleEval R A ι) (w' : SubmoduleEval R A κ) : ∃ p : SubmoduleEval R A (ι × κ),
    ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), p.eval U = (w.eval U).rectProd (w'.eval U) := by
  classical
  obtain ⟨a, ha⟩ := SubmoduleEval.sub_identity_eval_sub.{u} w κ
  obtain ⟨b, hb⟩ := SubmoduleEval.sub_identity_eval_sub.{u} w' ι
  refine ⟨a.inf (b.comap fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0), fun M U => ?_⟩
  rw [rectProd, ← ha, ← hb]
  rfl

theorem SubmoduleEval.eval_membership_eval_sub {I : Type*} {l : Filter I} {M : I → SubmoduleSystem.{u} R}
    {𝒱 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, SubmoduleSystem.ClosedImpl (𝒱 i)) {U : ∀ i, A → (M i).Sub Unit}
    (h : ∀ a, ∀ᶠ i in l, U i a ∈ 𝒱 i Unit) (w : SubmoduleEval R A ι) : ∀ᶠ i in l, w.eval (U i) ∈ 𝒱 i ι := by
  induction w with
  | gen a => exact h a
  | bot ι => exact .of_forall fun i => (c i).bot ι
  | inf _ _ h h' => exact (h.and h').mono fun i hi => (c i).inf _ hi.1 _ hi.2
  | sup _ _ h h' => exact (h.and h').mono fun i hi => (c i).sup _ hi.1 _ hi.2
  | map t _ h => exact h.mono fun i hi => (c i).map t _ hi
  | comap t _ h => exact h.mono fun i hi => (c i).comap t _ hi

theorem FiniteMassSubmoduleSystem.eval_sub_in_proof {I : Type*} {l : Filter I} [l.NeBot] {M : I → FiniteMassSubmoduleSystem.{u} R} {N : FiniteMassSubmoduleSystem.{u} R}
    {U : ∀ i, A → (M i).Sub Unit} {V : A → N.Sub Unit}
    (lim : ∀ {ι : Type} [Fintype ι] (w : SubmoduleEval R A ι), Tendsto (fun i => FiniteMassSubmoduleSystem.rank (M := M i) (w.eval (U i))) l
      (𝓝 (FiniteMassSubmoduleSystem.rank (M := N) (w.eval V))))
    {𝒱 subStepsClosed : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, SubmoduleSystem.ClosedImpl (𝒱 i)) (c' : ∀ i, SubmoduleSystem.ClosedImpl (subStepsClosed i))
    (h : ∀ i, (M i).Indep (𝒱 i) (subStepsClosed i)) {p p' : A → Prop} (hp : ∀ a, p a → ∀ᶠ i in l, U i a ∈ 𝒱 i Unit)
    (hp' : ∀ a, p' a → ∀ᶠ i in l, U i a ∈ subStepsClosed i Unit) {S : N.Sub ι} {T : N.Sub κ}
    (hS : SubmoduleSystem.GeneratedBy (Set.range fun a : Subtype p => V a) ι S) (hT : SubmoduleSystem.GeneratedBy (Set.range fun a : Subtype p' => V a) κ T) :
    FiniteMassSubmoduleSystem.rank (M := N) (S.rectProd T) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank T := by
  obtain ⟨w, rfl⟩ := (SubmoduleSystem.submodule_system_iff_submodule _ _).1 hS
  obtain ⟨w', rfl⟩ := (SubmoduleSystem.submodule_system_iff_submodule _ _).1 hT
  obtain ⟨s, hs⟩ := SubmoduleEval.sub_eq_eval_eval_sub.{u} Subtype.val w
  obtain ⟨t, ht⟩ := SubmoduleEval.sub_eq_eval_eval_sub.{u} Subtype.val w'
  obtain ⟨q, hq⟩ := SubmoduleEval.sub_eq_eval_step_rank_integrals.{u} s t
  rw [← hs, ← ht, ← hq]
  refine tendsto_nhds_unique (lim q) (((lim s).mul (lim t)).congr' ?_)
  filter_upwards [SubmoduleEval.eval_membership_eval_sub c (U := fun i (a : Subtype p) => U i a) (fun a => hp a a.2) w,
    SubmoduleEval.eval_membership_eval_sub c' (U := fun i (a : Subtype p') => U i a) (fun a => hp' a a.2) w'] with i hi hi'
  rw [hq, hs, ht, h i _ hi _ hi']

end ArithmeticProofFramework
