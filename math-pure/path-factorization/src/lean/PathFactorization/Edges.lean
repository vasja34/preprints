module

public import PathFactorization.Delay

/-! A two-point face whose normalized directions have zero pairing and whose
independent sum is marked. The proof includes both directions of the estimate. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open Filter Topology
open scoped NNReal Classical

variable {L : Type*} [CompleteRankLattice L] {v : Fin 2 → L2Filtration L}

theorem edge_lower (hu : ∀ i, radius (v i) = 1)
    (hp : conePairing (v 0) (v 1) = 0) (hd : 0 < depth v) :
    2 ≤ cost (depth v) := by
  have he := matrix_bound (direction v) (v 0) (v 1)
  have hw := he.trans ((le_abs_self _).trans (matrix_le_mul _ _))
  rw [unit_direction v hd,one_mul] at hw
  have hb : 2*depth v ≤ radius (v 0 ⊞₂ v 1) := by
    linarith [direction_clears v hd 0,direction_clears v hd 1]
  have hs := pow_le_pow_left₀ (by positivity) hb 2
  rw [pow_eq_matrix,hu,hu,hp] at hs
  rw [cost,le_div_iff₀ (pow_pos hd 2)]
  nlinarith

theorem exact_edge (S : ArithmeticGaussianGeometry) {f : Fin 2 → S.M.F} {I : Support}
    (hf : ∀ i, f i ∈ original (rational S) I) (hu : ∀ i, radius (f i) = 1)
    (hp : conePairing (f 0) (f 1) = 0)
    (hs : f 0 ⊞₂ f 1 ∈ original (rational S) I) :
    (Tendsto (fun t => rate (mass f t) t) atTop (𝓝 2)) ∧
    birth (common f (allMarks (rational S))) = 1 := by
  have he : clears f (f 0 ⊞₂ f 1) 1 := by
    intro i
    rw [matrix_identity]
    apply le_trans _ (matrix_bound _ _ _)
    fin_cases i
    · change 1 ≤ conePairing (f 0) (f 0) + conePairing (f 0) (f 1)
      rw [matrix_eq_pow,hu,hp]
      norm_num
    change 1 ≤ conePairing (f 1) (f 0) + conePairing (f 1) (f 1)
    rw [matrix_eq_pow,hu,matrix_identity (f 1) (f 0),hp]
    norm_num
  have hi : Conic (allMarks (rational S)) := by
    rintro _ ⟨x,⟨J,hx⟩,rfl⟩ t ht
    exact original_included (rational S) J (original_cone _ J _ ⟨_,hx,rfl⟩ t ht)
  obtain ⟨hm,ha⟩ := Mask.normalize_score hi (original_included (rational S) I hs) he
  rw [pow_eq_matrix,hp,hu,hu] at ha
  obtain ⟨hc,hc',hd⟩ := positive_supremum hm
  have hr := (cost_order hc' hd).mpr (score_ceiling f hc)
  have hb := edge_lower hu hp hd
  exact ⟨by rw [← (show cost (depth f) = 2 by linarith)]; exact event_cost S hf hu hd,
    by unfold birth; linarith⟩

variable {S : ArithmeticGaussianGeometry} {I : Support} {H : Mask.Three S.M.F}

def pairAt (H : Mask.Three S.M.F) (i j : Fin 3) : Fin 2 → S.M.F :=
  ![Mask.list H i,Mask.list H j]

structure IndependentPair (S : ArithmeticGaussianGeometry) (I : Support)
    (H : Mask.Three S.M.F) (i j : Fin 3) : Prop where
  orthogonal : conePairing (Mask.list H i) (Mask.list H j) = 0
  combined : Mask.list H i ⊞₂ Mask.list H j ∈ original (rational S) I

theorem three_edges {k : ℝ} (M : Mask.Experiment (rational S) I H k)
    (hp : ∀ i j, i ≠ j → IndependentPair S I H i j) (i j : Fin 3) (hij : i ≠ j) :
    Tendsto (fun t => rate (mass (pairAt (S:=S) H i j) t) t) atTop (𝓝 2) ∧
    birth (common (pairAt (S:=S) H i j) (allMarks (rational S))) = 1 := by
  refine exact_edge S (I:=I) (f:=pairAt (S:=S) H i j) ?_ ?_ (hp i j hij).orthogonal (hp i j hij).combined
  · intro l
    fin_cases l
    · exact M.supported i
    · exact M.supported j
  intro l
  fin_cases l
  · exact M.unit i
  · exact M.unit j

end PathFactorization
