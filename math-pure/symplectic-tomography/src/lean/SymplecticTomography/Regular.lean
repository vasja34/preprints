module
public import Mathlib
-- The chart proof unfolds the two coordinate maps of the implicit function theorem.
import all Mathlib.Analysis.Calculus.Implicit

@[expose] public section

/-! A scalar regular-value theorem for real analytic functions in finite dimension. -/

noncomputable section
open Filter Set Topology Module

namespace SymplecticTomography.Regular

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A local parametrization, with coordinates on a neighbourhood of the point. -/
structure Chart (s : Set E) (x : E) (p : F → E) (q : E → F) : Prop where
  analytic : AnalyticAt ℝ p (q x)
  coord : AnalyticAt ℝ q x
  left : ∀ᶠ t in 𝓝 (q x), p t ∈ s ∧ q (p t) = t
  right : ∀ᶠ y in 𝓝 x, y ∈ s → p (q y) = y

variable {s : Set E} {x : E} {p : F → E} {q : E → F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Chart.center (h : Chart s x p q) (hx : x ∈ s) : p (q x) = x :=
  h.right.self_of_nhds hx

theorem Chart.near (h : Chart s x p q) :
    ∀ᶠ y in 𝓝 x, Chart s y p q := by
  let := FiniteDimensional.completeSpace ℝ E
  let := FiniteDimensional.completeSpace ℝ F
  filter_upwards [h.coord.eventually_analyticAt, h.coord.continuousAt.eventually h.analytic.eventually_analyticAt,
    h.coord.continuousAt.eventually (eventually_eventually_nhds.mpr h.left),
    eventually_eventually_nhds.mpr h.right] with y hq ha hl hr
  exact ⟨ha, hq, hl, hr⟩

/-- A regular level is locally an analytic graph over a space of codimension one. -/
theorem level_chart {f : E → ℝ} (hf : AnalyticAt ℝ f x) (hd : fderiv ℝ f x ≠ 0) :
    let D := fderiv ℝ f x
    finrank ℝ (D.ker) + 1 = finrank ℝ E ∧
    ∃ (u : D.ker → E) (v : E → D.ker), Chart {y | f y = f x} x u v := by
  let := FiniteDimensional.completeSpace ℝ E
  let D := fderiv ℝ f x
  have hD : D.range = ⊤ := by
    obtain ⟨a, ha⟩ : ∃ a, D a ≠ 0 := by
      by_contra! h
      exact hd (ContinuousLinearMap.ext h)
    apply LinearMap.range_eq_top.mpr
    intro t
    refine ⟨(t / D a) • a, ?_⟩
    change D _ = _
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ ha]
  constructor
  · have h := D.toLinearMap.finrank_range_add_finrank_ker
    rw [hD, finrank_top, Module.finrank_self, add_comm] at h
    exact h
  let k := D.ker_closedComplemented_of_finiteDimensional_range
  let d := hf.hasStrictFDerivAt.implicitFunctionDataOfComplemented f D hD k
  let e := d.toOpenPartialHomeomorph
  have he : x ∈ e.source := d.pt_mem_toOpenPartialHomeomorph_source
  have front : ∀ y, (e y).1 = f y := fun _ => rfl
  have ha : AnalyticAt ℝ (⇑e) x := by
    exact hf.prod (((Classical.choose k).analyticAt (x - x)).comp (f := fun y => y - x)
      (analyticAt_id.sub analyticAt_const))
  have hb : AnalyticAt ℝ (⇑e.symm) (e x) :=
    e.analyticAt_symm' he ha d.hasStrictFDerivAt.hasFDerivAt.fderiv
  let u : D.ker → E := fun t => e.symm (f x, t)
  let v : E → D.ker := fun y => (e y).2
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · exact hb.comp_of_eq (f := fun t => (f x, t)) (analyticAt_const.prod analyticAt_id) rfl
  · exact ((ContinuousLinearMap.snd ℝ ℝ D.ker).analyticAt _).comp ha
  · have ht : (f x, v x) ∈ e.target := e.map_source he
    have hc : ContinuousAt (fun t : D.ker => (f x, t)) (v x) :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.eventually (e.open_target.eventually_mem ht)] with t ht'
    have h := e.right_inv ht'
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · filter_upwards [e.open_source.eventually_mem he] with y hy hfy
    change f y = f x at hfy
    change e.symm (f x, v y) = y
    rw [← hfy]
    exact e.left_inv hy


omit [FiniteDimensional ℝ E] in
theorem flat {f : E → ℝ} (hf : AnalyticAt ℝ f x)
    (hall : ∀ n : ℕ, 0 < n → iteratedFDeriv ℝ n f x = 0) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  obtain ⟨p, r, hr⟩ := hf
  have he : ∀ᶠ y in 𝓝 x, y - x ∈ Metric.eball (0 : E) r := by
    have ht : Tendsto (fun y => y - x) (𝓝 x) (𝓝 (0 : E)) := by
      simpa only [id_eq, sub_self] using (continuousAt_id (x := x)).tendsto.sub_const x
    exact ht.eventually (Metric.eball_mem_nhds 0 hr.r_pos)
  filter_upwards [he] with y hy
  have hs := hr.hasSum_iteratedFDeriv hy
  rw [add_sub_cancel] at hs
  have hz : ∀ n : ℕ, n ≠ 0 →
      (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f x (fun _ => y - x) = 0 := by
    intro n hn
    simp [hall n (Nat.pos_of_ne_zero hn)]
  simpa [iteratedFDeriv_zero_apply] using hs.unique (hasSum_single 0 hz)

omit [FiniteDimensional ℝ E] in
theorem analytic_iterate {f : E → ℝ} (hf : AnalyticAt ℝ f x) (n : ℕ) :
    AnalyticAt ℝ (iteratedFDeriv ℝ n f) x := by
  induction n with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp]
    exact ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv.analyticAt _).comp hf
  | succ n ih =>
    rw [iteratedFDeriv_succ_eq_comp_left]
    exact ((continuousMultilinearCurryLeftEquiv ℝ (n := n) (fun _ => E) ℝ).symm.toContinuousLinearEquiv.analyticAt _).comp ih.fderiv

/-- A countable set of possible values on a neighbourhood of each point suffices. -/
theorem countable_local {f : E → ℝ}
    (h : ∀ x ∈ s, ∃ b : Set ℝ, b.Countable ∧ ∀ᶠ y in 𝓝 x, y ∈ s → f y ∈ b) :
    (f '' s).Countable := by
  apply (HereditarilyLindelofSpace.isLindelof s).induction_on
    (p := fun t => (f '' t).Countable)
  · intro a b hab hb
    exact hb.mono (image_mono hab)
  · intro S hc ht
    simp only [sUnion_eq_biUnion, image_iUnion]
    apply hc.biUnion
    intro t hts
    exact ht t hts
  · intro x hx
    obtain ⟨b, hb, hxy⟩ := h x hx
    refine ⟨f ⁻¹' b, ?_, hb.mono (image_preimage_subset _ _)⟩
    exact mem_nhdsWithin_iff_eventually.mpr hxy


/-- Critical points where the function is analytic. No global domain assumption. -/
def critical (f : E → ℝ) : Set E :=
  {x | AnalyticAt ℝ f x ∧ fderiv ℝ f x = 0}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem critical_comp {f : E → ℝ} {u : F → E} {a : F}
    (hx : u a ∈ critical f) (hu : AnalyticAt ℝ u a) : a ∈ critical (f ∘ u) := by
  refine ⟨hx.1.comp hu, ?_⟩
  rw [fderiv_comp a hx.1.differentiableAt hu.differentiableAt, hx.2]
  rfl

omit [FiniteDimensional ℝ E] in
theorem scalar_slice {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : E → V} (ha : AnalyticAt ℝ g x) (hd : fderiv ℝ g x ≠ 0) :
    ∃ h : E → ℝ, AnalyticAt ℝ h x ∧ fderiv ℝ h x ≠ 0 ∧ ∀ y, g y = 0 → h y = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ g x v ≠ 0 := by
    by_contra! h
    exact hd (ContinuousLinearMap.ext h)
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv
  refine ⟨ℓ ∘ g, (ℓ.analyticAt _).comp ha, ?_, fun y hy => by simp [hy]⟩
  rw [fderiv_comp x ℓ.differentiableAt ha.differentiableAt, ℓ.hasFDerivAt.fderiv]
  intro h
  have hh := DFunLike.congr_fun h v
  simp [hℓ] at hh

/-- On each nonflat stratum an earlier derivative cuts out a regular hypersurface. -/
theorem critical_values (f : E → ℝ) : (f '' critical f).Countable := by
  classical
  suffices result : ∀ (n : ℕ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V], finrank ℝ V = n → ∀ g : V → ℝ, (g '' critical g).Countable from
    result _ rfl f
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hd g
    let flatPts : Set V := {a | a ∈ critical g ∧ ∀ k : ℕ, 0 < k → iteratedFDeriv ℝ k g a = 0}
    let layers (k : ℕ) : Set V := {a | a ∈ critical g ∧ iteratedFDeriv ℝ k g a = 0 ∧
      iteratedFDeriv ℝ (k + 1) g a ≠ 0}
    have low : (g '' flatPts).Countable := by
      apply countable_local
      intro a ha
      refine ⟨{g a}, countable_singleton _, ?_⟩
      filter_upwards [flat ha.1.1 ha.2] with y hy _ using hy
    have high (k : ℕ) : (g '' layers k).Countable := by
      apply countable_local
      intro a ha
      have hn : fderiv ℝ (iteratedFDeriv ℝ k g) a ≠ 0 := by
        intro he
        apply ha.2.2
        ext m
        rw [iteratedFDeriv_succ_apply_left, he]
        rfl
      obtain ⟨h, hh, hn', hz⟩ := scalar_slice (analytic_iterate ha.1.1 k) hn
      obtain ⟨hdeg, u, v, hc⟩ := level_chart hh hn'
      have hlt : finrank ℝ (fderiv ℝ h a).ker < n := by omega
      refine ⟨(g ∘ u) '' critical (g ∘ u), ih _ hlt rfl _, ?_⟩
      let := FiniteDimensional.completeSpace ℝ V
      filter_upwards [hc.right, hc.coord.continuousAt.eventually hc.analytic.eventually_analyticAt]
        with y hy hu hyl
      have he : u (v y) = y := hy ((hz y hyl.2.1).trans (hz a ha.2.1).symm)
      exact ⟨v y, critical_comp (he.symm ▸ hyl.1 : u (v y) ∈ critical g) hu, congrArg g he⟩
    apply (low.union (countable_iUnion high)).mono
    rintro _ ⟨a, ha, rfl⟩
    by_cases hh : ∀ k : ℕ, 0 < k → iteratedFDeriv ℝ k g a = 0
    · exact Or.inl ⟨a, ⟨ha, hh⟩, rfl⟩
    push Not at hh
    have first : iteratedFDeriv ℝ 1 g a = 0 := by
      ext m
      rw [iteratedFDeriv_one_apply, ha.2]
      rfl
    obtain ⟨k, hk, hk'⟩ : ∃ k : ℕ, iteratedFDeriv ℝ k g a = 0 ∧
        iteratedFDeriv ℝ (k + 1) g a ≠ 0 := by
      by_contra! h
      obtain ⟨k, hk, hn⟩ := hh
      apply hn
      clear hn
      induction k, hk using Nat.le_induction with
      | base => exact first
      | succ k _ ihk => exact h k ihk
    exact Or.inr (mem_iUnion.mpr ⟨k, a, ⟨ha, hk, hk'⟩, rfl⟩)

end SymplecticTomography.Regular

