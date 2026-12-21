import SymplecticTomography.Separator
import SymplecticTomography.Plane

/-! Explicit specializations for the lower bound, finite precision and integer separation. -/
noncomputable section
open Matrix Set Real Filter Topology
open scoped Matrix.Norms.Operator

namespace SymplecticTomography

theorem Regular.closed_level {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} {n : ℕ} {f : E → ℝ}
    (hs : Regular.Rich (n+1) s) (hf : AnalyticOnNhd ℝ f s) (hc : IsClosed s) :
    ∃ a ∈ f '' s, Regular.Rich n {x ∈ s | f x = a} ∧ IsClosed {x ∈ s | f x = a} := by
  obtain ⟨a,hr⟩ := Regular.select_level hs hf
  obtain ⟨x,hx,he⟩ := hr.1
  exact ⟨a,⟨x,hx,he⟩,hr,hf.continuousOn.preimage_isClosed_of_isClosed hc isClosed_singleton⟩

/-- In particular take the identity into a copy of the matrix space carrying
any other real norm. The coefficient can depend on that norm. -/
theorem Last.coercive_image {ι E : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Finset (Label ι))
    (h : ∀ u : Label ι, (∀ v ∈ V, u ⬝ᵥ v = 0) → u = 0) (T : Form ι →ₗ[ℝ] E) :
    ∃ c > (0 : ℝ), ∀ H : Form ι, H.PosSemidef → c * ‖T H‖ ≤ Last.cost V H := by
  obtain ⟨c,hc,he⟩ := Last.coercive V h
  obtain ⟨d,hd,hb⟩ := (LinearMap.toContinuousLinearMap T).bound
  refine ⟨c/d,div_pos hc hd,fun H hH => ?_⟩
  calc
    _ ≤ c/d * (d * ‖H‖) := mul_le_mul_of_nonneg_left (hb H) (div_pos hc hd).le
    _ = c * ‖H‖ := by rw [← mul_assoc,div_mul_cancel₀ _ hd.ne']
    _ ≤ Last.cost V H := he H hH

namespace Plane

/-- Even reporting the joint fraction rounded to the nearest multiple of
10^(-(n+1)) cannot give a uniform absolute bound for the missing entry. -/
theorem decimal_collision (n : ℕ) (R : ℝ) :
    ∃ G ∈ model I, ∃ H ∈ model I,
      readRank (.cut (axis x)) G = readRank (.cut (axis x)) H ∧
      round ((10:ℝ)^(n+1)*axisMeet x y G) = round ((10:ℝ)^(n+1)*axisMeet x y H) ∧
      R < H y y - G y y := by
  let m := 5*(10:ℤ)^n
  have ht : Tendsto (fun b => (10:ℝ)^(n+1)*axisMeet x y (sample b)) atTop (𝓝 (m:ℝ)) := by
    rw [show (m:ℝ) = (10:ℝ)^(n+1)*(1/2) by unfold m; push_cast; ring]
    exact near_parallel.const_mul _
  have hr : ∀ᶠ b in atTop, round ((10:ℝ)^(n+1)*axisMeet x y (sample b)) = m := by
    filter_upwards [ht.eventually (Ioo_mem_nhds
      (show (m:ℝ)-1/2 < m by linarith) (show (m:ℝ) < m+1/2 by linarith))] with b hb
    exact round_eq_iff.mpr ⟨hb.1.le,hb.2⟩
  have h₁ := (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_id).eventually hr
  obtain ⟨b,hb,hc,hd,he⟩ := (hr.and (h₁.and
    ((eventually_gt_atTop R).and (eventually_gt_atTop 0)))).exists
  refine ⟨sample b,sample_mem _,sample (b+1),sample_mem _,?_,hb.trans hc.symm,?_⟩
  · simp [readRank]
  · rw [second,second]
    nlinarith

end Plane

open Polynomial

variable {ι : Type} [Fintype ι] {A B : Sq ι}

theorem along_degree (A : Sq ι) (u z : Vec ι) : (alongPoly A u z).natDegree ≤ 2 := by
  unfold alongPoly
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · simp
    · exact (natDegree_mul_C_le _ _).trans (by simp)
  · exact (natDegree_mul_C_le _ _).trans (by simp)

/-- A pair distinguished by either recipe rules out at most two natural step counts. -/
theorem collision_count (v w : Grid ι)
    (h : integerEnergy v A ≠ integerEnergy v B ∨ integerEnergy w A ≠ integerEnergy w B) :
    let T := {n : ℕ | integerEnergy (along v w n) A = integerEnergy (along v w n) B}
    T.Finite ∧ T.ncard ≤ 2 := by
  classical
  let z := realLabel w - realLabel v
  let P := alongPoly A (realLabel v) z - alongPoly B (realLabel v) z
  have hd : P.natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (max_le (along_degree ..) (along_degree ..))
  have ev (t : ℝ) : P.eval t =
      energy (realLabel v + t • z) A - energy (realLabel v + t • z) B := by
    rw [show P = _ from rfl, eval_sub, along_eval, along_eval]
  have hn : P ≠ 0 := by
    intro hz
    rcases h with h | h
    · apply h
      simpa [hz, sub_eq_zero, integerEnergy] using (ev 0).symm
    · apply h
      simpa [hz, z, sub_eq_zero, integerEnergy] using (ev 1).symm
  let r : Finset ℝ := P.roots.toFinset
  let T := {n : ℕ | integerEnergy (along v w n) A = integerEnergy (along v w n) B}
  have hm : MapsTo (fun n : ℕ => (n:ℝ)) T (r : Set ℝ) := by
    intro n he
    change (n:ℝ) ∈ P.roots.toFinset
    rw [Multiset.mem_toFinset,mem_roots hn,IsRoot,ev,sub_eq_zero]
    simpa only [T,mem_ofPred,integerEnergy,real_along] using he
  have hj : Function.Injective (fun n : ℕ => (n:ℝ)) := Nat.cast_injective
  exact ⟨((r.finite_toSet).preimage hj.injOn).subset hm,
    (Set.ncard_le_ncard_of_injOn _ hm hj.injOn r.finite_toSet).trans
      ((Set.ncard_coe_finset r).le.trans
        (P.roots.toFinset_card_le.trans ((card_roots' P).trans hd)))⟩

end SymplecticTomography
