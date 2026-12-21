import SymplecticTomography.Decoder
import SymplecticTomography.EnergyUpper

/-! Exact range and uniqueness of the normalized upper triangle. -/

noncomputable section
open Matrix Set

namespace SymplecticTomography

variable {ι : Type} [Fintype ι] [LinearOrder ι]
  {G H : Form ι} {A : Sq ι} {r : ι → Vec ι}

/-- Column j is stored first. Entries with i greater than j are ignored. -/
def columnCode (G : Form ι) (j i : ι) :=
  G (.inl i) (.inr j) / Real.sqrt (G (.inr j) (.inr j))

def represents (A : Sq ι) (r : ι → Vec ι) (G : Form ι) :=
  G ∈ model ι ∧ G.toBlocks₁₁ = A ∧ ∀ j i, i ≤ j → columnCode G j i = r j i

def admissible (A : Sq ι) (r : ι → Vec ι) :=
  A.PosDef ∧ ∀ j, radiusSq A (headSet j) (r j) < 1

theorem assembled_code {S : Sq ι} (hS : Sᵀ = S) (A : Sq ι) (j i : ι) :
    columnCode (assemble A S) j i = (A *ᵥ S.col j) i / scale A (A⁻¹ j j) (S.col j) := by
  rw [columnCode, mixed_entry, diagonal_formula hS, scale]

theorem code_unique (hG : G ∈ model ι) (hH : H ∈ model ι)
    (ha : G.toBlocks₁₁ = H.toBlocks₁₁)
    (he : ∀ j i, i ≤ j → columnCode G j i = columnCode H j i) : G = H := by
  obtain ⟨A,S,T,hA,hS,hT,rfl,rfl⟩ := model_pair hG hH ha
  suffices S = T by rw [this]
  apply symmetric_agree hS hT
  intro j ht
  let data := columnCode (assemble A T) j
  have hs : reads A (headSet j) (A⁻¹ j j) (S.col j) data := by
    intro i hi
    exact (assembled_code hS A j i).symm.trans (he j i (mem_head.mp hi))
  have htm : reads A (headSet j) (A⁻¹ j j) (T.col j) data :=
    fun i _ => (assembled_code hT A j i).symm
  have htail : ∀ i ∉ headSet j, S.col j i = T.col j i :=
    fun i hi => ht i (lt_of_not_ge (mt mem_head.mpr hi))
  exact (decode_left hA hA.inv.diag_pos htail hs).symm.trans
    (decode_left hA hA.inv.diag_pos (fun _ _ => rfl) htm)

theorem code_necessary (h : represents A r G) : admissible A r := by
  obtain ⟨hg, rfl, hr⟩ := h
  obtain ⟨A,S,hA,hS,rfl⟩ := model_cases hg
  refine ⟨hA, fun j => ?_⟩
  change radiusSq A (headSet j) (r j) < 1
  apply compatible (u := S.col j) hA (hA.inv.diag_pos (i := j))
  exact fun i hi => (assembled_code hS A j i).symm.trans (hr j i (mem_head.mp hi))

theorem code_sufficient (h : admissible A r) : ∃ G, represents A r G := by
  let ok (j : ι) (u : Vec ι) := reads A (headSet j) (A⁻¹ j j) u (r j)
  obtain ⟨S, hS, hs⟩ := symmetric_assembly ok (by
    intro j z
    obtain ⟨ht, hr, _⟩ := decode_right h.1 (h.1.inv.diag_pos (i := j)) z (h.2 j)
    exact ⟨_, (fun i hi => ht i (mt mem_head.mp hi.not_ge)), hr⟩)
  refine ⟨assemble A S, assemble_model h.1 hS, rfl, fun j i hi => ?_⟩
  exact (assembled_code hS A j i).trans (hs j i (mem_head.mpr hi))

/-- Full equivalence. The inequalities certify existence as well as uniqueness. -/
theorem exact_image (A : Sq ι) (r : ι → Vec ι) :
    (∃! G, represents A r G) ↔ admissible A r := by
  refine ⟨fun ⟨_, h, _⟩ => code_necessary h, fun h => ?_⟩
  obtain ⟨G, hG⟩ := code_sufficient h
  exact ⟨G, hG, fun H hH => code_unique hH.1 hG.1 (hH.2.1.trans hG.2.1.symm)
    (fun j i hi => (hH.2.2 j i hi).trans (hG.2.2 j i hi).symm)⟩

end SymplecticTomography

