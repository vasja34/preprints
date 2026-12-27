import SymplecticTomography.Mixed

/-! The two upper triangles are a nonredundant storage format.
The first stores positive cuts on the diagonal and intersections elsewhere. -/
noncomputable section
open Matrix Set

namespace SymplecticTomography.Mixed

variable {ι : Type} [Fintype ι] [LinearOrder ι] {G : Form ι} {t : Parameters ι}

def dict (G : Form ι) : Parameters ι :=
  (pack G.toBlocks₁₁, fun p => columnCode G p.val.2 p.val.1)

def cols (t : Parameters ι) (j i : ι) := t.2 (ordered i j)
def domain (ι : Type) [Fintype ι] [LinearOrder ι] :=
  {t : Parameters ι | admissible (fill t.1) (cols t)}

omit [Fintype ι] in
theorem ordered_eq {i j : ι} (h : i ≤ j) : ordered i j = ⟨(i,j),h⟩ := by
  simp [ordered, min_eq_left h, max_eq_right h]

theorem dict_iff :
    G ∈ model ι ∧ dict G = t ↔ represents (fill t.1) (cols t) G := by
  constructor
  · rintro ⟨hg,rfl⟩
    refine ⟨hg, (fill_pack (symmetric (leading_pos hg))).symm, fun j i hi => ?_⟩
    rw [cols, ordered_eq hi]; rfl
  · rintro ⟨hg,ha,hr⟩
    refine ⟨hg, Prod.ext ?_ ?_⟩
    · exact (congrArg pack ha).trans (pack_fill t.1)
    · funext ⟨⟨i,j⟩,h⟩
      have he := hr j i h
      rw [cols, ordered_eq h] at he
      exact he

theorem dict_image (t : Parameters ι) : (∃! G ∈ model ι, dict G = t) ↔ t ∈ domain ι := by
  simp only [dict_iff]
  exact exact_image _ _

def collect (G : Form ι) : Parameters ι :=
  (fun p => readRank (left p) G, fun p => readRank (right p) G)

def diag (t : Parameters ι) (i : ι) := decodeTail (t.1 ⟨(i,i), le_rfl⟩)

def convert (t : Parameters ι) : Parameters ι :=
  (fun p => if p.val.1 = p.val.2 then diag t p.val.1 else
      unsector (t.1 p) * (Real.sqrt (diag t p.val.1) * Real.sqrt (diag t p.val.2)),
    fun p => Real.sqrt (diag t p.val.1) * unsector (t.2 p))

def rawBox (ι : Type) [LinearOrder ι] := {t : Parameters ι |
  (∀ p, t.1 p ∈ Ioo (0 : ℝ) (1/2)) ∧ (∀ p, t.2 p ∈ Ioo (0 : ℝ) (1/2))}

def rawDomain (ι : Type) [Fintype ι] [LinearOrder ι] :=
  rawBox ι ∩ convert ⁻¹' domain ι

theorem axis_sector (G : Form ι) (a b : Phase ι) :
    axisMeet a b G = sector (corr (axis a) (axis b) G) := by
  simp only [axisMeet, overlap, ite_eq_right (axis_ne _)]

theorem collect_mem (hg : G ∈ model ι) : collect G ∈ rawBox ι := by
  constructor
  · rintro ⟨⟨i,j⟩,h⟩
    by_cases h' : i = j
    · subst j
      simp only [collect, left, ↓reduceIte, readRank, energy_axis]
      exact tail_open hg.1.diag_pos
    · simp only [collect, left, ite_eq_right h', readRank]
      rw [show overlap _ _ _ = _ from axis_sector G (.inl i) (.inl j)]
      exact sector_open (axis_corr_strict hg.1 (by simp [h']))
  · rintro ⟨⟨i,j⟩,h⟩
    change axisMeet (.inl i) (.inr j) G ∈ Ioo _ _
    rw [axis_sector]
    exact sector_open (axis_corr_strict hg.1 (by simp))

theorem diag_collect (hg : G ∈ model ι) (i : ι) :
    diag (collect G) i = G (.inl i) (.inl i) := by
  simp only [diag, collect, left, ↓reduceIte, readRank, energy_axis, tail_left hg.1.diag_pos.le]

theorem convert_collect (hg : G ∈ model ι) : convert (collect G) = dict G := by
  apply Prod.ext
  · funext ⟨⟨i,j⟩,h⟩
    by_cases h' : i = j
    · subst j
      simp only [convert, ↓reduceIte]
      exact diag_collect hg i
    simp only [convert, diag_collect hg, ite_eq_right h']
    simp only [collect, left, readRank, ite_eq_right h']
    rw [show overlap _ _ _ = _ from axis_sector G (.inl i) (.inl j),
      sector_left (corr_mem hg.1 (axis_ne _) (axis_ne _)), axis_corr, div_mul_cancel₀]
    · rfl
    · exact (mul_pos (Real.sqrt_pos.mpr hg.1.diag_pos) (Real.sqrt_pos.mpr hg.1.diag_pos)).ne'
  · funext ⟨⟨i,j⟩,h⟩
    change Real.sqrt (diag (collect G) i) * unsector (axisMeet (.inl i) (.inr j) G) =
      columnCode G j i
    rw [diag_collect hg, axis_sector, sector_left (corr_mem hg.1 (axis_ne _) (axis_ne _)),
      code_corr hg]

omit [Fintype ι] in
theorem convert_injective : InjOn convert (rawBox ι) := by
  intro t ht s hs he
  have hd (i) : diag t i = diag s i :=
    by simpa only [convert, ↓reduceIte] using congrArg (fun u : Parameters ι => u.1 ⟨(i,i),le_rfl⟩) he
  have hp (i) : 0 < Real.sqrt (diag s i) := Real.sqrt_pos.mpr (tail_right (hs.1 _)).1
  apply Prod.ext
  · funext p
    obtain ⟨⟨i,j⟩,h⟩ := p
    by_cases h' : i = j
    · subst j
      exact (tail_right (ht.1 _)).2.symm.trans ((congrArg tailRank (hd i)).trans
        (tail_right (hs.1 _)).2)
    let p : Up ι := ⟨(i,j),h⟩
    have hc := congrArg (fun u : Parameters ι => u.1 p) he
    simp only [convert, p, ite_eq_right h', hd] at hc
    have hu := mul_right_cancel₀ (mul_pos (hp i) (hp j)).ne' hc
    exact (sector_right (ht.1 _)).symm.trans ((congrArg sector hu).trans (sector_right (hs.1 _)))
  · funext p
    have hc := congrArg (fun u : Parameters ι => u.2 p) he
    simp only [convert, hd] at hc
    have hu := mul_left_cancel₀ (hp _).ne' hc
    exact (sector_right (ht.2 _)).symm.trans ((congrArg sector hu).trans (sector_right (hs.2 _)))

/-- Exact compatibility in the original rank units, including all strict endpoints. -/
theorem raw_image (t : Parameters ι) :
    (∃! G ∈ model ι, collect G = t) ↔ t ∈ rawDomain ι := by
  constructor
  · rintro ⟨G,⟨hg,rfl⟩,_⟩
    refine ⟨collect_mem hg, ?_⟩
    rw [mem_preimage, convert_collect hg]
    exact code_necessary (dict_iff.mp ⟨hg,rfl⟩)
  · rintro ⟨hb,hd⟩
    obtain ⟨G,⟨hg,he⟩,hu⟩ := (dict_image (convert t)).mpr hd
    refine ⟨G, ⟨hg,convert_injective (collect_mem hg) hb ((convert_collect hg).trans he)⟩, ?_⟩
    rintro H ⟨hh,rfl⟩
    exact hu H ⟨hh,(convert_collect hh).symm⟩

end SymplecticTomography.Mixed
