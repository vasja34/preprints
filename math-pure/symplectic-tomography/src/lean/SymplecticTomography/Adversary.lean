import SymplecticTomography.Regular

/-! Exact decision trees and the dimension left along an adversarial branch. -/

noncomputable section
open Set Filter Topology Module

namespace SymplecticTomography

/-- The next query may depend arbitrarily on the transcript.
Shorter paths can be extended by repeating an observation. -/
inductive Solves {X Q Y : Type} (read : Q → X → ℝ) (target : X → Y) :
    ℕ → Set X → Prop
  | done {s : Set X} (same : ∀ x ∈ s, ∀ y ∈ s, target x = target y) : Solves read target 0 s
  | ask {n : ℕ} {s : Set X} (q : Q)
      (next : ∀ a, Solves read target n {x ∈ s | read q x = a}) : Solves read target (n+1) s

namespace Solves

variable {X Q Y : Type} {read : Q → X → ℝ} {target : X → Y}
  {n : ℕ} {s : Set X}

theorem restrict (h : Solves read target n s) {t : Set X} (ht : t ⊆ s) :
    Solves read target n t := by
  induction h generalizing t with
  | done same => exact .done fun x hx y hy => same x (ht hx) y (ht hy)
  | ask q _ ih => exact .ask q fun a => ih a fun _ hx => ⟨ht hx.1, hx.2⟩

theorem extend [Nonempty Q] (h : Solves read target n s) {m : ℕ} (hn : n ≤ m) :
    Solves read target m s := by
  induction m, hn using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact .ask (Classical.arbitrary Q) fun _ => ih.restrict fun _ hx => hx.1

/-- A change of scale or a simulation with one value per simulating fibre
preserves all deterministic protocols. -/
theorem simulate {Q' : Type} {other : Q' → X → ℝ}
    (h : Solves read target n s)
    (sim : ∀ q, ∃ q', ∀ x ∈ s, ∀ y ∈ s, other q' x = other q' y → read q x = read q y) :
    Solves other target n s := by
  induction h with
  | done same => exact .done same
  | @ask n s q _ ih =>
    obtain ⟨r, hr⟩ := sim q
    refine .ask r fun a => ?_
    obtain ⟨b, hb⟩ : ∃ b, {x ∈ s | other r x = a} ⊆ {x ∈ s | read q x = b} := by
      by_cases he : ∃ x ∈ s, other r x = a
      · obtain ⟨x, hx, hxa⟩ := he
        exact ⟨read q x, fun y hy => ⟨hy.1, hr y hy.1 x hx (hy.2.trans hxa.symm)⟩⟩
      · exact ⟨0, fun y hy => False.elim (he ⟨y, hy⟩)⟩
    refine (ih b ?_).restrict hb
    intro q'
    obtain ⟨r', hr'⟩ := sim q'
    exact ⟨r', fun x hx y hy => hr' x hx.1 y hy.1⟩

end Solves

namespace Regular

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {s : Set E} {x : E} {n : ℕ} {f : E → ℝ}

/-- Chart dimensions may vary but they are always at least the specified number. -/
inductive Patch (n : ℕ) (s : Set E) (x : E) : Prop where
  | mk {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      {p : V → E} {q : E → V} (dim : n ≤ finrank ℝ V) (chart : Chart s x p q) :
      Patch n s x

def Rich (n : ℕ) (s : Set E) := s.Nonempty ∧ ∀ x ∈ s, Patch n s x

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Chart.cut {p : F → E} {q : E → F} (h : Chart s x p q) (hx : x ∈ s)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : V → F} {v : F → V}
    (h' : Chart {z | (f ∘ p) z = (f ∘ p) (q x)} (q x) u v) :
    Chart {y ∈ s | f y = f x} x (p ∘ u) (v ∘ q) := by
  have hc := h'.center (show q x ∈ {z | (f ∘ p) z = (f ∘ p) (q x)} from rfl)
  refine ⟨h.analytic.comp_of_eq h'.analytic hc, h'.coord.comp h.coord, ?_, ?_⟩
  · have ht : Tendsto u (𝓝 (v (q x))) (𝓝 (q x)) := by
      have ht := h'.analytic.continuousAt.tendsto
      rwa [hc] at ht
    filter_upwards [h'.left, ht.eventually h.left] with t ht' hu
    have he : f (p (u t)) = f (p (q x)) := ht'.1
    exact ⟨⟨hu.1, he.trans (congrArg f (h.center hx))⟩, by simp only [Function.comp_apply, hu.2, ht'.2]⟩
  · filter_upwards [h.right, h.coord.continuousAt.eventually h'.right] with y hy hy' hm
    have he : f (p (q y)) = f (p (q x)) := by rw [hy hm.1, h.center hx, hm.2]
    simp only [Function.comp_apply, hy' he, hy hm.1]

theorem bad_countable (hs : Rich (n+1) s) (hf : AnalyticOnNhd ℝ f s) :
    (f '' {x ∈ s | ¬ Patch n {y ∈ s | f y = f x} x}).Countable := by
  apply countable_local
  intro x hx
  obtain @⟨V, _, _, _, p, q, hd, hc⟩ := hs.2 x hx.1
  refine ⟨(f ∘ p) '' critical (f ∘ p), critical_values _, ?_⟩
  filter_upwards [hc.near] with y hy hm
  have he := hy.center hm.1
  refine ⟨q y, ⟨(hf y hm.1).comp_of_eq hy.analytic he, ?_⟩, congrArg f he⟩
  by_contra hn
  obtain ⟨hdeg, u, v, h⟩ := level_chart ((hf y hm.1).comp_of_eq hy.analytic he) hn
  exact hm.2 (.mk (by omega) (hy.cut hm.1 h))

/-- Choosing an actual answer costs at most one dimension. If every attainable value
is exceptional, the observation is fixed on smaller balls in each chart. -/
theorem select_level (hs : Rich (n+1) s) (hf : AnalyticOnNhd ℝ f s) :
    ∃ a, Rich n {x ∈ s | f x = a} := by
  classical
  by_cases hc : (f '' s).Countable
  · obtain ⟨x, hx⟩ := hs.1
    refine ⟨f x, ⟨x, hx, rfl⟩, ?_⟩
    intro y hy
    obtain @⟨V, _, _, _, p, q, hd, h⟩ := hs.2 y hy.1
    let := FiniteDimensional.completeSpace ℝ E
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
      (h.left.and h.analytic.eventually_analyticAt)
    let b := Metric.ball (q y) r
    have he (t) (ht : t ∈ b) := hball ht
    have hcont : ContinuousOn (f ∘ p) b :=
      fun t ht => ((hf _ (he t ht).1.1).continuousAt.comp
        (he t ht).2.continuousAt).continuousWithinAt
    have hsmall : ((f ∘ p) '' b).Subsingleton :=
      hc.isTotallyDisconnected _ (by
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨p t, (he t ht).1.1, rfl⟩)
        ((convex_ball (q y) r).isPreconnected.image _ hcont)
    refine .mk (Nat.le_of_succ_le hd) (p := p) (q := q)
      ⟨h.analytic, h.coord, ?_, ?_⟩
    · filter_upwards [Metric.ball_mem_nhds (q y) hr] with t ht
      have eq : f (p t) = f (p (q y)) :=
        hsmall (mem_image_of_mem _ ht) (mem_image_of_mem _ (Metric.mem_ball_self hr))
      exact ⟨⟨(he t ht).1.1, by rw [eq, h.center hy.1, hy.2]⟩, (he t ht).1.2⟩
    · filter_upwards [h.right] with z hz hzs using hz hzs.1
  · have hu := bad_countable hs hf
    obtain ⟨a, ⟨x, hx, rfl⟩, ha⟩ := not_subset.mp (mt (fun h => hu.mono h) hc)
    refine ⟨f x, ⟨x, hx, rfl⟩, ?_⟩
    intro y hy
    by_contra h
    apply ha
    exact ⟨y, ⟨hy.1, by rwa [hy.2]⟩, hy.2⟩


/-- A real-valued injection on a two-sided arc cannot have its minimum at the centre. -/
theorem Patch.no_min (h : Patch 1 s x) (hx : x ∈ s)
    (hf : ContinuousOn f s) (hin : InjOn f s) (hm : ∀ y ∈ s, f x ≤ f y) : False := by
  obtain @⟨V, _, _, _, p, q, hd, hc⟩ := h
  have := finrank_pos_iff.mp (show 0 < finrank ℝ V from hd)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let line (t : ℝ) : V := q x + t • v
  have hl : Continuous line := by unfold line; fun_prop
  have hz : line 0 = q x := by simp [line]
  have ht := hl.tendsto 0
  rw [hz] at ht
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (hc.left.and hc.analytic.eventually_analyticAt))
  let a := -(r / 2)
  let b := r / 2
  have ha : a < 0 := by unfold a; linarith
  have hbb : 0 < b := by unfold b; linarith
  have hab := (ha.trans hbb).le
  have hh (t) (h : t ∈ Icc a b) := hb (y := t) (by
    rw [Real.dist_eq, sub_zero, abs_lt]
    change - (r / 2) ≤ t ∧ t ≤ r / 2 at h
    constructor <;> linarith)
  let g := f ∘ p ∘ line
  have hgo : g 0 = f x := by simp only [g, Function.comp_apply, hz, hc.center hx]
  have hc' : ContinuousOn g (Icc a b) := by
    apply hf.comp
    · exact fun t ht => ((hh t ht).2.continuousAt.comp hl.continuousAt).continuousWithinAt
    · exact fun t ht => (hh t ht).1.1
  have hi : InjOn g (Icc a b) := by
    intro t ht u hu he
    have heq := congrArg q (hin (hh t ht).1.1 (hh u hu).1.1 he)
    rw [(hh t ht).1.2, (hh u hu).1.2] at heq
    exact smul_left_injective ℝ hv (add_left_cancel heq)
  have hzero : (0 : ℝ) ∈ Icc a b := ⟨ha.le, hbb.le⟩
  rcases le_total (g a) (g b) with h | h
  · have hlt := hc'.strictMonoOn_of_injOn_Icc hab h hi (left_mem_Icc.mpr hab) hzero ha
    rw [hgo] at hlt
    exact hlt.not_ge (hm _ (hh a (left_mem_Icc.mpr hab)).1.1)
  · have hlt := hc'.strictAntiOn_of_injOn_Icc hab h hi hzero (right_mem_Icc.mpr hab) hbb
    rw [hgo] at hlt
    exact hlt.not_ge (hm _ (hh b (right_mem_Icc.mpr hab)).1.1)

theorem Rich.not_singleton (h : Rich 1 s) (he : s.Subsingleton) : False := by
  obtain ⟨x, hx⟩ := h.1
  exact (h.2 x hx).no_min hx (f := fun _ => 0) continuousOn_const
    (fun _ hy _ hz _ => he hy hz) (fun _ _ => le_rfl)

variable {Q : Type} {read : Q → E → ℝ}

theorem dimension_bound (hs : Rich (n+1) s) (hf : ∀ q, AnalyticOnNhd ℝ (read q) s) :
    ¬ Solves read id n s := by
  intro h
  induction n generalizing s with
  | zero =>
    cases h with
    | done same => exact hs.not_singleton fun _ hx _ hy => same _ hx _ hy
  | succ n ih =>
    cases h with
    | ask q next =>
      obtain ⟨a, ha⟩ := select_level hs (hf q)
      exact ih ha (fun q' => (hf q').mono fun _ hx => hx.1) (next a)

/-- The extra obstruction when no admissible final scalar separates a rich fibre. -/
theorem last_bound (P : Set E → Prop)
    (step : ∀ t, P t → ∀ q a, P {x ∈ t | read q x = a})
    (last : ∀ t, P t → Rich 1 t → ∀ q, ¬ InjOn (read q) t)
    (hp : P s) (hs : Rich (n+1) s) (hf : ∀ q, AnalyticOnNhd ℝ (read q) s) :
    ¬ Solves read id (n+1) s := by
  intro h
  induction n generalizing s with
  | zero =>
    cases h with
    | ask q next =>
      apply last s hp hs q
      intro x hx y hy hxy
      cases next (read q y) with
      | done same => exact same x ⟨hx, hxy⟩ y ⟨hy, rfl⟩
  | succ n ih =>
    cases h with
    | ask q next =>
      obtain ⟨a, ha⟩ := select_level hs (hf q)
      exact ih (step s hp q a) ha (fun q' => (hf q').mono fun _ hx => hx.1) (next a)

end Regular
end SymplecticTomography

