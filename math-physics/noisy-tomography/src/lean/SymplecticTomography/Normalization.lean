import SymplecticTomography.Mixed

/-! The complete ambiguity of original-column intersections. -/
noncomputable section
open Matrix Set

namespace SymplecticTomography

variable {ι : Type} [Fintype ι] [LinearOrder ι]
  {G H : Form ι} {a : Vec ι}

def factors (a : Vec ι) : Label ι := Sum.elim a (fun i => (a i)⁻¹)

def stretch (a : Vec ι) (G : Form ι) :=
  (diagonal (factors a))ᵀ * G * diagonal (factors a)

def normalizeBy (G : Form ι) (i : ι) := (Real.sqrt (G (.inl i) (.inl i)))⁻¹

def normalized (G : Form ι) := stretch (normalizeBy G) G

def paired (G H : Form ι) := ∃ a : Vec ι, (∀ i, 0 < a i) ∧ H = stretch a G

theorem stretch_entry (a : Vec ι) (G : Form ι) (i j : Phase ι) :
    stretch a G i j = factors a i * G i j * factors a j := by
  rw [stretch, diagonal_transpose, mul_diagonal, diagonal_mul]

theorem stretch_mem (ha : ∀ i, 0 < a i) : diagonal (factors a) ∈ symplecticGroup ι ℝ := by
  have hl (i) : a i * (a i)⁻¹ = 1 := mul_inv_cancel₀ (ha i).ne'
  have hr : (fun i => (a i)⁻¹ * a i) = fun _ => 1 :=
    funext fun i => inv_mul_cancel₀ (ha i).ne'
  rw [SymplecticGroup.mem_iff, diagonal_transpose, factors, ← fromBlocks_diagonal, J,
    fromBlocks_multiply, fromBlocks_multiply]
  simp [diagonal_mul_diagonal, hl, hr, -diagonal_neg]

theorem stretch_model (ha : ∀ i, 0 < a i) (hg : G ∈ model ι) : stretch a G ∈ model ι :=
  congruence hg (stretch_mem ha)

omit [Fintype ι] [LinearOrder ι] in
theorem factor_pos (ha : ∀ i, 0 < a i) (i : Phase ι) : 0 < factors a i := by
  cases i with
  | inl i => exact ha i
  | inr i => exact inv_pos.mpr (ha i)

theorem stretch_length (ha : ∀ i, 0 < a i) (G : Form ι) (i : Phase ι) :
    Real.sqrt (stretch a G i i) = factors a i * Real.sqrt (G i i) := by
  rw [stretch_entry, show factors a i * G i i * factors a i = factors a i ^ 2 * G i i by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (factor_pos ha i).le]

theorem stretch_angles (ha : ∀ i, 0 < a i) (hg : G ∈ model ι) (i j : Phase ι) :
    axisMeet i j (stretch a G) = axisMeet i j G := by
  apply (overlap_eq (stretch_model ha hg).1 hg.1 (axis_ne _) (axis_ne _)).mpr
  rw [axis_corr, axis_corr, stretch_length ha, stretch_length ha, stretch_entry]
  have hi := (factor_pos ha i).ne'
  have hj := (factor_pos ha j).ne'
  field_simp

theorem normalize_pos (hg : G ∈ model ι) (i : ι) : 0 < normalizeBy G i :=
  inv_pos.mpr (Real.sqrt_pos.mpr hg.1.diag_pos)

theorem normalized_model (hg : G ∈ model ι) : normalized G ∈ model ι :=
  stretch_model (normalize_pos hg) hg

theorem normalized_diag (hg : G ∈ model ι) (i : ι) :
    normalized G (.inl i) (.inl i) = 1 := by
  rw [normalized, stretch_entry, factors, Sum.elim_inl, normalizeBy]
  have hp : 0 < G (.inl i) (.inl i) := hg.1.diag_pos
  have hn := Real.sqrt_pos.mpr hp
  field_simp
  exact (Real.sq_sqrt hp.le).symm

theorem normalized_angles (hg : G ∈ model ι) (i j : Phase ι) :
    axisMeet i j (normalized G) = axisMeet i j G :=
  stretch_angles (normalize_pos hg) hg i j

theorem normalized_eq (hg : G ∈ model ι) (hh : H ∈ model ι) (hm : angleMatch G H) :
    normalized G = normalized H := by
  apply mixed_unique (normalized_model hg) (normalized_model hh)
  · exact fun i => (normalized_diag hg i).trans (normalized_diag hh i).symm
  · unfold angleMatch
    simp only [normalized_angles hg, normalized_angles hh]
    exact hm

theorem all_angles (hg : G ∈ model ι) (hh : H ∈ model ι) (hn : normalized G = normalized H)
    (i j : Phase ι) : axisMeet i j G = axisMeet i j H := by
  rw [← normalized_angles hg, ← normalized_angles hh, hn]

theorem stretch_comp (a b : Vec ι) (G : Form ι) :
    stretch b (stretch a G) = stretch (b * a) G := by
  have he (i : Phase ι) : factors (b * a) i = factors b i * factors a i := by
    cases i <;> simp [factors, mul_comm]
  ext i j
  rw [stretch_entry, stretch_entry, stretch_entry, he, he]
  ring

theorem stretch_cancel (ha : ∀ i, 0 < a i) (G : Form ι) : stretch a⁻¹ (stretch a G) = G := by
  have he : a⁻¹ * a = 1 := funext fun i => inv_mul_cancel₀ (ha i).ne'
  rw [stretch_comp, he]
  have hf : factors (1 : Vec ι) = 1 := by
    funext i
    cases i <;> simp [factors]
  rw [stretch, hf]
  simp [Pi.one_def]

/-- All labelled angles agree exactly on paired positive diagonal orbits. -/
theorem orbit_iff (hg : G ∈ model ι) (hh : H ∈ model ι) :
    paired G H ↔ ∀ i j, axisMeet i j G = axisMeet i j H := by
  constructor
  · rintro ⟨a, ha, rfl⟩ i j
    exact (stretch_angles ha hg i j).symm
  · intro h
    have hn := normalized_eq hg hh ⟨fun _ _ _ => h _ _, fun _ _ _ => h _ _⟩
    refine ⟨(normalizeBy H)⁻¹ * normalizeBy G,
      fun i => mul_pos (inv_pos.mpr (normalize_pos hh i)) (normalize_pos hg i), ?_⟩
    rw [← stretch_comp]
    change H = stretch _ (normalized G)
    rw [hn]
    exact (stretch_cancel (normalize_pos hh) H).symm

theorem normalized_unique (hg : G ∈ model ι) (hh : H ∈ model ι) (ho : paired G H)
    (hu : ∀ i : ι, H (.inl i) (.inl i) = 1) : H = normalized G := by
  have h := (orbit_iff hg hh).mp ho
  apply mixed_unique hh (normalized_model hg)
  · exact fun i => (hu i).trans (normalized_diag hg i).symm
  · exact ⟨fun i j _ => ((normalized_angles hg (.inl i) (.inl j)).trans (h _ _)).symm,
      fun i j _ => ((normalized_angles hg (.inl i) (.inr j)).trans (h _ _)).symm⟩

end SymplecticTomography

