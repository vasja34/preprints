import SymplecticTomography.Inverse

/-! Global analytic coordinates in raw rank units. -/
noncomputable section
open Matrix Set Topology Filter
open scoped Matrix.Norms.Operator

namespace SymplecticTomography.Mixed
variable {ι : Type} [Fintype ι] [LinearOrder ι] {G : Form ι} {t : Parameters ι}

theorem analytic_axis (hg : G ∈ model ι) {i j : Phase ι} (h : i ≠ j) :
    AnalyticAt ℝ (axisMeet i j) G := by
  have he : axisMeet i j = sector ∘ corr (axis i) (axis j) := funext fun _ => axis_sector _ i j
  rw [he]
  exact (sector_analytic (axis_corr_strict hg.1 h)).comp (corr_analytic hg.1 _ _)

theorem analytic_collect (hg : G ∈ model ι) : AnalyticAt ℝ collect G := by
  refine AnalyticAt.prod (vec_analytic ?_) (vec_analytic ?_)
  · rintro ⟨⟨i,j⟩,h⟩
    by_cases h' : i = j
    · simp only [left, ite_eq_left h', readRank, energy_axis]
      exact (tail_analytic hg.1.diag_pos).comp
        (f := fun G : Form ι => G (.inl i) (.inl i)) (at_entry analyticAt_id _ _)
    · simp only [left, ite_eq_right h', readRank]
      exact analytic_axis hg (show (Sum.inl i : Phase ι) ≠ Sum.inl j by simp [h'])
  · rintro ⟨⟨i,j⟩,h⟩
    exact analytic_axis hg (show Sum.inl i ≠ Sum.inr j by simp)

theorem rawBox_open : IsOpen (rawBox ι) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  exact (eventually_all.mpr (fun p => (show ContinuousAt (fun u : Parameters ι => u.1 p) t
    by fun_prop).preimage_mem_nhds (isOpen_Ioo.mem_nhds (ht.1 p)))).and
      (eventually_all.mpr (fun p => (show ContinuousAt (fun u : Parameters ι => u.2 p) t
        by fun_prop).preimage_mem_nhds (isOpen_Ioo.mem_nhds (ht.2 p))))

theorem analytic_convert (ht : t ∈ rawBox ι) : AnalyticAt ℝ convert t := by
  have hl (p : Up ι) : AnalyticAt ℝ (fun u : Parameters ι => u.1 p) t :=
    linear_analytic _ (fun _ _ => rfl) (fun _ _ => rfl) _
  have hr (p : Up ι) : AnalyticAt ℝ (fun u : Parameters ι => u.2 p) t :=
    linear_analytic _ (fun _ _ => rfl) (fun _ _ => rfl) _
  have hd (i : ι) : AnalyticAt ℝ (fun u => diag u i) t :=
    (decode_analytic (ht.1 ⟨(i,i),le_rfl⟩)).comp (f := fun u : Parameters ι => u.1 ⟨(i,i),le_rfl⟩)
      (hl ⟨(i,i),le_rfl⟩)
  have hs (i : ι) : AnalyticAt ℝ (fun u => Real.sqrt (diag u i)) t :=
    (sqrt_analytic (tail_right (ht.1 _)).1).comp (f := fun u => diag u i) (hd i)
  refine AnalyticAt.prod (vec_analytic ?_) (vec_analytic ?_)
  · intro p
    by_cases h : p.val.1 = p.val.2
    · simp only [ite_eq_left h]
      exact hd _
    · simp only [ite_eq_right h]
      exact ((unsector_analytic _).comp (hl p)).fun_mul ((hs _).fun_mul (hs _))
  · intro p
    exact (hs _).fun_mul ((unsector_analytic _).comp (hr p))

theorem raw_open : IsOpen (rawDomain ι) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  exact inter_mem (rawBox_open.mem_nhds ht.1)
    ((analytic_convert ht.1).continuousAt.preimage_mem_nhds (domain_open.mem_nhds ht.2))

def decode (t : Parameters ι) := recover (convert t)

theorem collect_raw (hg : G ∈ model ι) : collect G ∈ rawDomain ι :=
  ⟨collect_mem hg, show convert (collect G) ∈ domain ι by rw [convert_collect hg]; exact dict_mem hg⟩

theorem decode_left_raw (hg : G ∈ model ι) : decode (collect G) = G := by
  rw [decode, convert_collect hg, recover_dict hg]

theorem decode_right_raw (ht : t ∈ rawDomain ι) : decode t ∈ model ι ∧ collect (decode t) = t := by
  obtain ⟨G,⟨hg,rfl⟩,_⟩ := (raw_image _).mpr ht
  rw [decode_left_raw hg]
  exact ⟨hg, rfl⟩

theorem analytic_decode (ht : t ∈ rawDomain ι) : AnalyticAt ℝ decode t :=
  (analytic_recover ht.2).comp (analytic_convert ht.1)

theorem global_coordinates :
    IsOpen (rawDomain ι) ∧ BijOn collect (model ι) (rawDomain ι) ∧
    InvOn decode collect (model ι) (rawDomain ι) ∧
    AnalyticOnNhd ℝ collect (model ι) ∧ AnalyticOnNhd ℝ decode (rawDomain ι) := by
  have hi : InvOn decode collect (model ι) (rawDomain ι) :=
    ⟨fun _ hg => decode_left_raw hg, fun _ ht => (decode_right_raw ht).2⟩
  exact ⟨raw_open, ⟨fun _ hg => collect_raw hg, hi.1.injOn,
    fun t ht => ⟨_, decode_right_raw ht⟩⟩, hi, fun _ hg => analytic_collect hg,
    fun _ ht => analytic_decode ht⟩

end SymplecticTomography.Mixed
