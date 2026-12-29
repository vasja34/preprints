module

public import FlagResolution.FiniteQueries

/-! # Averaging within the finite convex hull of realizable tables -/

@[expose] public section
noncomputable section
namespace FlagResolution.Cells
open Set MeasureTheory

variable (K : Type) [Field K] {S : Finset ℝ} (pos : ∀ a ∈ S, (0:ℝ) < a)
include pos

theorem single_hull {r : ℝ} (hr : 0 < r) :
    (fun i : ListOf S => clipped (ramp r) i) ∈ convexHull ℝ (records K S) := by
  let g (x : Vec S) (i : ListOf S) := clipped (fraction x) i
  have e : (fun i : ListOf S => clipped (ramp r) i) = g (target S r) :=
    funext fun i => (same_cuts _ i.property (fun _ => target_value pos hr)).symm
  rw [e]
  refine inside_hull g (continuous_pi fun i => table_continuous _) (target_box pos hr) ?_
    (record_finite K S) ?_
  · exact fun _ hx _ hy _ _ a b h => funext fun i => works _ hx hy a b h
  intro x hx
  exact (available K pos).mpr ⟨x,integer_levels pos hr hx,fun _ => rfl⟩

theorem average_hull :
    (fun i : ListOf S => flat Q i) ∈ convexHull ℝ (records K S) := by
  let f (r : ℝ) (i : ListOf S) := clipped (ramp r) i
  have h : Integrable f radial := integrable_pi_iff.mpr fun i => clipped_int i
  have c := ((record_finite K S).isCompact_convexHull ℝ).isClosed
  have e : (∫ r, f r ∂radial) = fun i : ListOf S => flat Q i := by
    funext i
    let L : (ListOf S → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact (L.integral_comp_comm h).symm.trans (integral_table i)
  rw [← e]
  exact (convex_convexHull ℝ _).integral_mem c
    (radial_ae.mono fun r hr => single_hull K pos hr) h

theorem finite_model :
    ∃ P : Law, Finite P.Ω ∧ (∀ w, (P.run w).scalars = ⟨K,inferInstance⟩ ∧ (P.run w).dim ≤ 2*3^S.card) ∧
      P.matchesOn (flat Q) (cuts S) := by
  classical
  have f := record_finite K S
  have t := average_hull K pos
  rw [f.convexHull_eq] at t
  obtain ⟨l,nn,sum,e⟩ := t
  rw [Finset.centerMass_eq_of_sum_1 _ _ sum] at e
  let T := f.toFinset
  have h (j : T) : j.val ∈ records K S := f.mem_toFinset.mp j.property
  choose run fld dim re using (fun j => (h j).2)
  let mass : Mix.Mass T := ⟨fun j => l j.val,fun j => nn _ (f.mem_toFinset.mp j.property),by
    rw [← sum,← Finset.sum_coe_sort]
    exact hasSum_fintype _⟩
  refine ⟨Mix.law mass run,by change Finite T; infer_instance,fun j => ⟨fld j,dim j⟩,?_⟩
  intro i hi
  let a : ListOf S := ⟨i,hi⟩
  have v := congrFun e a
  rw [Finset.sum_apply,← Finset.sum_coe_sort] at v
  apply Mix.mean
  have b (j : T) : (run j).read i = j.val a := re j a
  simp_rw [b]
  change HasSum (fun j : T => l j.val * j.val a) _
  exact v ▸ hasSum_fintype _

end FlagResolution.Cells
