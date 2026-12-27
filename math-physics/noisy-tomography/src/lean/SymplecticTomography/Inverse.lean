import SymplecticTomography.AnalyticColumns

/-! Analyticity of the entire inverse, including its moving ellipsoids.
An arbitrary value outside the image never enters the proof. -/
noncomputable section
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

namespace SymplecticTomography.Mixed

variable {ι : Type} [Fintype ι] [LinearOrder ι] {t : Parameters ι} {G : Form ι}

theorem analytic_block (t : Parameters ι) :
    AnalyticAt ℝ (fun u : Parameters ι => fill u.1) t :=
  linear_analytic _ (fun _ _ => rfl) (fun _ _ => rfl) _

theorem analytic_data (t : Parameters ι) (j : ι) :
    AnalyticAt ℝ (fun u => cols u j) t :=
  linear_analytic _ (fun _ _ => rfl) (fun _ _ => rfl) _

theorem domain_open : IsOpen (domain ι) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  change admissible _ _ at ht
  have ha := analytic_block t
  have hb : ∀ᶠ u : Parameters ι in 𝓝 t, ∀ j,
      radiusSq (fill u.1) (headSet j) (cols u j) < 1 :=
    eventually_all.mpr fun j => (analytic_radius ha ht.1 (analytic_data t j) (headSet j)).continuousAt.eventually (gt_mem_nhds (ht.2 j))
  filter_upwards [hb, ha.continuousAt.eventually (near_positive ht.1)] with u hu hp
  exact ⟨hp (fill_symm _),hu⟩

open Classical in
def recover (t : Parameters ι) : Form ι :=
  if h : t ∈ domain ι then ((dict_image t).mpr h).exists.choose else 1

theorem recover_spec (ht : t ∈ domain ι) :
    recover t ∈ model ι ∧ dict (recover t) = t := by
  rw [recover, dite_eq_left ht]
  exact ((dict_image t).mpr ht).exists.choose_spec

theorem dict_mem (hg : G ∈ model ι) : dict G ∈ domain ι :=
  code_necessary (dict_iff.mp ⟨hg,rfl⟩)

theorem recover_dict (hg : G ∈ model ι) : recover (dict G) = G :=
  ((dict_image _).mpr (dict_mem hg)).unique (recover_spec (dict_mem hg)) ⟨hg,rfl⟩

def solution (t : Parameters ι) := shear (recover t)

theorem solution_spec (ht : t ∈ domain ι) :
    (solution t)ᵀ = solution t ∧ assemble (fill t.1) (solution t) = recover t := by
  have he := (dict_iff.mp (recover_spec ht)).2.1
  rw [← he]
  exact decompose (recover_spec ht).1

/-- Only entries strictly below j are supplied. They come from columns
strictly to its right. -/
def tailAt (j : ι) (t : Parameters ι) : Vec ι :=
  fun i => if j < i then solution t j i else 0

theorem solution_step (ht : t ∈ domain ι) (j : ι) :
    decodeColumn (fill t.1) (headSet j) ((fill t.1)⁻¹ j j) (tailAt j t) (cols t j) =
      (solution t).col j := by
  obtain ⟨hs,he⟩ := solution_spec ht
  have hr := (dict_iff.mp (recover_spec ht)).2.2
  change admissible _ _ at ht
  apply decode_left ht.1 ht.1.inv.diag_pos
  · intro i hi
    rw [tailAt, ite_eq_left (lt_of_not_ge (mt mem_head.mpr hi))]
    exact congrArg (fun S : Sq ι => S j i) hs
  · intro i hi
    rw [← assembled_code hs (fill t.1) j i, he]
    exact hr j i (mem_head.mp hi)

theorem solution_columns (ht : t ∈ domain ι) (j : ι) :
    AnalyticAt ℝ (fun u => (solution u).col j) t := by
  classical
  let bad := Finset.univ.filter (fun i : ι => ¬AnalyticAt ℝ (fun u => (solution u).col i) t)
  by_contra hj
  have hb : bad.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let k := bad.max' hb
  apply (Finset.mem_filter.mp (bad.max'_mem hb)).2
  have hz : AnalyticAt ℝ (tailAt k) t := by
    apply vec_analytic
    intro i
    by_cases h : k < i
    · have hi : AnalyticAt ℝ (fun u => (solution u).col i) t := by
        by_contra hi
        exact h.not_ge (Finset.le_max' bad i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
      simp only [tailAt, ite_eq_left h]
      exact at_index hi k
    · simp only [tailAt, ite_eq_right h]
      exact analyticAt_const
  have hs : admissible (fill t.1) (cols t) := ht
  have hc := at_entry ((analytic_inverse hs.1).comp (f := fun u : Parameters ι => fill u.1)
    (analytic_block t)) k k
  apply (analytic_column (analytic_block t) hs.1 hc hs.1.inv.diag_pos (analytic_data t k) hz
    (headSet k) (hs.2 k)).congr
  filter_upwards [domain_open.mem_nhds ht] with u hu
  exact solution_step hu k

theorem analytic_recover (ht : t ∈ domain ι) : AnalyticAt ℝ recover t := by
  let par (u : Parameters ι) := (u.1, pack (solution u))
  have ha : AnalyticAt ℝ par t := by
    refine (linear_analytic (fun u : Parameters ι => u.1) (fun _ _ => rfl)
      (fun _ _ => rfl) t).prod (vec_analytic ?_)
    intro p
    exact at_index (solution_columns ht p.val.2) p.val.1
  have hp : (fill (par t).1).PosDef := (show admissible _ _ from ht).1
  apply ((analytic_parameterize hp).comp ha).congr
  filter_upwards [domain_open.mem_nhds ht] with u hu
  simp only [Function.comp_apply, par, parameterize, fill_pack (solution_spec hu).1,
    (solution_spec hu).2]

end SymplecticTomography.Mixed
