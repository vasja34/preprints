import SymplecticTomography.EnergyLower

/-! A local lower bound for all C¹ scalar observations. In contrast to the
energy obstruction, this argument has no need to retain closed fibres. -/
noncomputable section
open Filter Set Topology Module
open scoped Matrix.Norms.Operator

namespace SymplecticTomography.Local

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem level {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 1 f x)
    (hd : fderiv ℝ f x ≠ 0) :
    let D := fderiv ℝ f x
    finrank ℝ D.ker + 1 = finrank ℝ E ∧
    ∃ (u : D.ker → E) (v : E → D.ker), u (v x) = x ∧ ContDiffAt ℝ 1 u (v x) ∧
      ∀ᶠ t in 𝓝 (v x), f (u t) = f x ∧ v (u t) = t := by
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
  have hs := hf.hasStrictFDerivAt (hf.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  let d := hs.implicitFunctionDataOfComplemented f D hD k
  let e := d.toOpenPartialHomeomorph
  have he : x ∈ e.source := d.pt_mem_toOpenPartialHomeomorph_source
  have ha : ContDiffAt ℝ 1 (⇑e) x :=
    hf.prodMk (((Classical.choose k).contDiff.contDiffAt).comp x
      (contDiffAt_id.sub contDiffAt_const))
  have hb : ContDiffAt ℝ 1 (⇑e.symm) (e x) :=
    e.contDiffAt_symm (e.map_source he) (by rw [e.left_inv he]; exact d.hasStrictFDerivAt.hasFDerivAt)
      (by rw [e.left_inv he]; exact ha)
  let u : D.ker → E := fun t => e.symm (f x,t)
  let v : E → D.ker := fun y => (e y).2
  refine ⟨u,v,e.left_inv he,?_,?_⟩
  · exact hb.comp (f := fun t => (f x,t)) (v x) (contDiffAt_const.prodMk contDiffAt_id)
  · have ht : (f x, v x) ∈ e.target := e.map_source he
    have hc : ContinuousAt (fun t : D.ker => (f x,t)) (v x) :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.eventually (e.open_target.eventually_mem ht)] with t ht'
    have h := e.right_inv ht'
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

inductive Family (n : ℕ) (s : Set E) : Prop where
  | mk {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
      {p : D → E} {q : E → D} {x : D} (dim : n ≤ finrank ℝ D)
      (reg : ContDiffAt ℝ 1 p x) (left : ∀ᶠ t in 𝓝 x, p t ∈ s ∧ q (p t) = t) : Family n s

variable {s : Set E} {n : ℕ}
omit [FiniteDimensional ℝ E] in
theorem shrink {f : E → ℝ} (h : Family (n+1) s) (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) :
    ∃ a, Family n {x ∈ s | f x = a} := by
  obtain @⟨D,_,_,_,p,q,x,hD,hp,hq⟩ := h
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (hq.and (hp.eventually (by simp)))
  let S := Metric.ball x r
  have d (z) (hz : z ∈ S) := hb hz
  have h (z) (hz : z ∈ S) : ContDiffAt ℝ 1 (f ∘ p) z :=
    (hf _ (d _ hz).1.1).comp z (d _ hz).2
  by_cases h₀ : ∀ z ∈ S, fderiv ℝ (f ∘ p) z = 0
  · have he (z) (hz : z ∈ S) := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x r).isPreconnected
      (show DifferentiableOn ℝ (f ∘ p) S from fun z hz =>
        ((h z hz).differentiableAt one_ne_zero).differentiableWithinAt) h₀ hz (Metric.mem_ball_self hr)
    refine ⟨f (p x),.mk (q := q) (by omega) hp ?_⟩
    filter_upwards [Metric.ball_mem_nhds x hr] with z hz
    exact ⟨⟨(d _ hz).1.1,he z hz⟩,(d _ hz).1.2⟩
  push Not at h₀
  obtain ⟨z,hz,hd⟩ := h₀
  obtain ⟨hk,u,v,he,hu,hv⟩ := level (h z hz) hd
  refine ⟨f (p z),.mk (p := p ∘ u) (q := v ∘ q) (x := v z) (by omega)
    (ContDiffAt.comp _ (by rw [he]; exact (d _ hz).2) hu) ?_⟩
  have ht := hu.continuousAt.tendsto
  rw [he] at ht
  filter_upwards [ht.eventually (Metric.isOpen_ball.eventually_mem hz),hv] with t ht' h'
  refine ⟨⟨(d _ ht').1.1,h'.1⟩,?_⟩
  simp only [Function.comp_apply,(d _ ht').1.2,h'.2]

omit [FiniteDimensional ℝ E] in
theorem bound {Q : Type} {read : Q → E → ℝ} (h : Solves read id n s)
    (ha : ∀ q x, x ∈ s → ContDiffAt ℝ 1 (read q) x) (hs : Family (n+1) s) : False := by
  induction h with
  | done same =>
    obtain @⟨D,_,_,_,p,q,x,hD,hp,hq⟩ := hs
    have := finrank_pos_iff.mp (show 0 < finrank ℝ D from hD)
    obtain ⟨t,ht,hne⟩ := ((hq.filter_mono (nhdsWithin_le_nhds (s := {x}ᶜ))).and
      self_mem_nhdsWithin).exists
    have he := congrArg q (same (p t) ht.1 (p x) hq.self_of_nhds.1)
    exact hne (ht.2.symm.trans (he.trans hq.self_of_nhds.2))
  | ask q _ ih =>
    obtain ⟨a,h⟩ := shrink hs (ha q)
    exact ih a (fun r x hx => ha r x hx.1) h

theorem smooth_lower {ι Q : Type} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {read : Q → Form ι → ℝ} (ha : ∀ q G, G ∈ model ι → ContDiffAt ℝ 1 (read q) G)
    (h : Solves read id n (model ι)) : budget ι ≤ n := by
  by_contra! hn
  apply bound h ha
  have hg : (1 : Form ι) ∈ model ι := model_one
  have ht : n + 1 ≤ finrank ℝ (Parameters ι) := by
    rwa [finrank_prod,finrank_pi,← two_mul,up_card]
  exact .mk ht (model_chart hg).analytic.contDiffAt (model_chart hg).left

end SymplecticTomography.Local
