-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.CauchySeqTendstoConstNhds
public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.SurjectiveIff

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.RelAddEdistTheory
universe u

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

def congr (M : MeasuredSubmoduleSystem.{u} R) : M.toSubmoduleSystem.RealZMODCondition where
  le A B := M.rel A B = 0
  of_le := M.rel_eq_zero_of_le
  trans {_ _ A B C} h h' := le_zero_iff.1 ((rel_bound_trans M A B C).trans (by rw [h, h', add_zero]))
  inf C h := le_zero_iff.1 ((rel_bound_to_measured_submodule_system M _ _ C).trans h.le)
  sup C h := le_zero_iff.1 ((rel_le_enn_real M _ _ C).trans h.le)
  map t _ _ h := le_zero_iff.1 ((rel_bound_finite_mass_submodule_system M t _ _).trans h.le)
  comap t _ _ h := le_zero_iff.1 ((rel_bound_rel_identity M t _ _).trans h.le)

theorem rel_bound_congr {M : MeasuredSubmoduleSystem.{u} R} {A A' B B' : M.toSubmoduleSystem.Sub ι} (hA : M.rel A A' = 0) (hB : M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (rel_bound_trans M A A' B).trans (add_le_add le_rfl (rel_bound_trans M A' B' B))

theorem inf_eq_left_inf_le_right {M : MeasuredSubmoduleSystem.{u} R} {N : SubmoduleSystem.{u} R} (φ : M.toSubmoduleSystem.Hom N)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    {r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞}
    (hr : ∀ ι [Fintype ι] A B, r (φ.app ι A) (φ.app ι B) = M.rel A B) : SubmoduleSystemRelSubRelMapDataMeasuredSubmoduleSystem N r where
  rel_eq_zero {ι _ X Y} h := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← inf_eq_left.2 h, ← φ.app_identity, hr, M.rel_eq_zero_of_le inf_le_right]
  hRelIdentity {ι _} X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← φ.app_identity, hr, hr, M.rel_inf]
  rel_add {ι _ X Y Z} h h' := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    obtain ⟨C, rfl⟩ := hs ι Z
    rw [← inf_eq_right.2 h, ← inf_eq_right.2 h', ← φ.app_identity, ← φ.app_identity, hr, hr, hr,
      M.rel_add inf_le_left inf_le_left]
  rel_map {ι κ _ _} t X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs κ Y
    rw [← φ.app_map, ← φ.app_sup, ← φ.app_comap, hr, hr, M.rel_map]

theorem app_filter_iff {M N : MeasuredSubmoduleSystem.{u} R} (hM : M.IsComplete) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hr : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : N.IsComplete :=
  cauchy_seq_tendsto_const_nhds fun ι _ X hX => by
    choose A hA using fun n => hs ι (X n)
    obtain ⟨B, hB⟩ := exists_lim_sig hM (A := A) (by simpa only [cauchy_seq_iff_rel, ← hA, hr] using hX)
    exact ⟨φ.app ι B, by simpa only [filter_iff, ← hA, hr] using hB⟩

theorem surjective_eq_rel (M : MeasuredSubmoduleSystem.{u} R) (h : M.IsComplete) : ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toSubmoduleSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hle⟩ := M.toSubmoduleSystem.surjective_iff (congr M)
  choose σ hσ using hs
  have hr : ∀ ι [Fintype ι] (A B : M.toSubmoduleSystem.Sub ι), M.rel (σ ι (φ.app ι A)) (σ ι (φ.app ι B)) = M.rel A B :=
    fun ι _ A B => le_antisymm (rel_bound_congr ((hle ι _ _).1 (hσ ι _).le) ((hle ι _ _).1 (hσ ι _).ge))
      (rel_bound_congr ((hle ι _ _).1 (hσ ι _).ge) ((hle ι _ _).1 (hσ ι _).le))
  have hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι) := fun ι _ X => ⟨_, hσ ι X⟩
  let P : MeasuredSubmoduleSystem.{u} R := .subringLinearMap N (fun {ι} _ X Y => M.rel (σ ι X) (σ ι Y)) (inf_eq_left_inf_le_right φ hs hr)
  refine ⟨⟨P, fun {ι _ X Y} h₀ => ?_, app_filter_iff (N := P) h φ hs hr⟩, φ, hs, hr⟩
  rw [← hσ ι X, ← hσ ι Y]
  exact (hle ι _ _).2 h₀

section Extend
variable {M : SubmoduleSystem.{u} R} {N : MeasuredSubmoduleSystem.{u} R} {P : CompleteMeasuredSubmoduleSystem.{u} R} {φ : M.Hom N.toSubmoduleSystem} {ψ : M.Hom P.toSubmoduleSystem} {c : ℝ≥0}

theorem sub_gt_app_congr (hφ : ∀ B : N.toSubmoduleSystem.Sub ι, ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) (B : N.toSubmoduleSystem.Sub ι) :
    ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) := by
  have h : B ∈ closure (Set.range (φ.app ι)) := EMetric.mem_closure_iff.2 fun ε hε =>
    (hφ B ε hε).elim fun A hA => ⟨_, ⟨A, rfl⟩, by rwa [edist_comm]⟩
  obtain ⟨X, hX, lim⟩ := mem_closure_iff_seq_limit.1 h
  choose A hA using hX
  exact ⟨A, by simpa only [hA] using lim⟩

theorem tendsto_gt_mul_congr {α : Type*} {l : Filter α} {a : α → ℝ≥0∞} {b : ℝ≥0∞} (c : ℝ≥0) (h : Tendsto a l (𝓝 b)) :
    Tendsto (fun x => c * a x) l (𝓝 (c * b)) := ENNReal.Tendsto.const_mul h (.inr ENNReal.coe_ne_top)

theorem sub_gt_app (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    {B : N.toSubmoduleSystem.Sub ι} (hB : ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B)) :
    ∃ C : P.toSubmoduleSystem.Sub ι, ∀ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) →
      Tendsto (fun n => ψ.app ι (A n)) atTop (𝓝 C) := by
  obtain ⟨A₀, h₀⟩ := hB
  have rangeBoundTendstoGtAtTop : CauchySeq fun n => ψ.app ι (A₀ n) := cauchy_seq_iff_rel.2 fun ε hε => by
    have lim := tendsto_gt_mul_congr c (tendsto_gt_rel (h₀.comp tendsto_fst) (h₀.comp (tendsto_snd (f := atTop))))
    rw [rel_eq_zero_rel_identity, mul_zero, prod_atTop_atTop_eq] at lim
    obtain ⟨k, hk⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 lim ε hε)
    exact ⟨max k.1 k.2, fun m hm n hn => (h _ _).trans_le (hk (m, n) ⟨le_of_max_le_left hm, le_of_max_le_right hn⟩)⟩
  obtain ⟨C, hC⟩ := exists_lim_sig P.complete rangeBoundTendstoGtAtTop
  refine ⟨C, fun A hA => filter_iff.2 ?_⟩
  have is_open_mem_target : Tendsto (fun n => edist (ψ.app ι (A n)) (ψ.app ι (A₀ n))) atTop (𝓝 0) := by
    simpa only [edist_self, edist_eq_rel, h, ← mul_add, rel_eq_zero_rel_identity, add_zero, mul_zero] using tendsto_gt_mul_congr c (hA.edist h₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [edist_eq_rel] using is_open_mem_target.add (filter_iff.1 hC)) (fun _ => zero_le)
    fun n => edist_triangle (ψ.app ι (A n)) (ψ.app ι (A₀ n)) C

theorem app_eq_rel (hφ : ∀ ι [Fintype ι] (B : N.toSubmoduleSystem.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toSubmoduleSystem.Hom P.toSubmoduleSystem, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  have seq := fun ι [Fintype ι] => sub_gt_app_congr (hφ ι)
  choose f hf using fun ι [Fintype ι] B => sub_gt_app (h ι) (seq ι B)
  have ext : ∀ ι [Fintype ι] A, f ι (φ.app ι A) = ψ.app ι A := fun ι _ A =>
    b_eq_c_cauchy_seq_tendsto_const_nhds (hf ι _ (fun _ => A) tendsto_const_nhds) tendsto_const_nhds
  let χ : N.toSubmoduleSystem.Hom P.toSubmoduleSystem :=
    { app ι _ :=
        { toFun := f ι
          map_sup' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine b_eq_c_cauchy_seq_tendsto_const_nhds (hf ι _ (fun n => A n ⊔ B n) (by simpa using tendsto_gt_cauchy_seq_tendsto_const_nhds hA hB)) ?_
            simpa using tendsto_gt_cauchy_seq_tendsto_const_nhds (hf ι X A hA) (hf ι Y B hB)
          map_inf' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine b_eq_c_cauchy_seq_tendsto_const_nhds (hf ι _ (fun n => A n ⊓ B n) (by simpa using tendsto_gt_inst_complete_space_sub hA hB)) ?_
            simpa using tendsto_gt_inst_complete_space_sub (hf ι X A hA) (hf ι Y B hB)
          map_top' := by simpa using ext ι ⊤
          map_bot' := by simpa using ext ι ⊥ }
      app_map {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq ι X
        refine b_eq_c_cauchy_seq_tendsto_const_nhds (hf κ _ (fun n => (A n).map t) (by simpa only [φ.app_map] using tendsto_gt_matrix t hA)) ?_
        simp only [ψ.app_map]
        exact tendsto_gt_matrix t (hf ι X A hA)
      app_comap {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq κ X
        refine b_eq_c_cauchy_seq_tendsto_const_nhds (hf ι _ (fun n => (A n).comap t)
          (by simpa only [φ.app_comap] using tendsto_gt_comap_submodule t hA)) ?_
        simp only [ψ.app_comap]
        exact tendsto_gt_comap_submodule t (hf κ X A hA) }
  refine ⟨χ, ⟨ext, fun ι _ X Y => ?_⟩, fun χ' ⟨ext', scale⟩ => SubmoduleSystem.Hom.ext fun ι _ X => ?_⟩
  · obtain ⟨A, hA⟩ := seq ι X
    obtain ⟨B, hB⟩ := seq ι Y
    refine tendsto_nhds_unique (tendsto_gt_rel (hf ι X A hA) (hf ι Y B hB)) ?_
    simpa only [h] using tendsto_gt_mul_congr c (tendsto_gt_rel hA hB)
  · obtain ⟨A, hA⟩ := seq ι X
    refine b_eq_c_cauchy_seq_tendsto_const_nhds ?_ (hf ι X A hA)
    simpa only [filter_iff, ← ext', scale, ← mul_add, mul_zero] using tendsto_gt_mul_congr c (filter_iff.1 hA)
end Extend

end ArithmeticProofFramework.RelAddEdistTheory
