import SymplecticTomography.Coordinates

/-! The last quadratic reading. Include it in the spanning test. A positive
sum of energies is proper on the closed model. A common blind direction
gives a symplectic transvection preserving the entire transcript. -/

noncomputable section
open Matrix Set
open scoped Matrix.Norms.Operator

namespace SymplecticTomography
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem congruence {G T : Form ι} (hG : G ∈ model ι) (hT : T ∈ symplecticGroup ι ℝ) :
    Tᵀ * G * T ∈ model ι := by
  have hu := (isUnit_iff_isUnit_det _).mpr (SymplecticGroup.symplectic_det hT)
  exact ⟨by rw [← conjTranspose_eq_transpose_of_trivial]
            exact hG.1.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hu),
    mul_mem (mul_mem (SymplecticGroup.transpose_mem hT) hG.2) hT⟩

namespace Last
variable {s : Set (Form ι)}

def move (u : Label ι) (t : ℝ) : Form ι := 1 + t • vecMulVec (J ι ℝ *ᵥ u) u

theorem move_mem (u : Label ι) (t : ℝ) : move u t ∈ symplecticGroup ι ℝ := by
  let w := J ι ℝ *ᵥ u
  let N := vecMulVec w u
  have hv : u ᵥ* J ι ℝ = -w := by rw [← mulVec_transpose, J_transpose, neg_mulVec]
  have hzero : w ⬝ᵥ u = 0 := by
    have h : u ⬝ᵥ w = -w ⬝ᵥ u := (dotProduct_mulVec u (J ι ℝ) u).trans (by rw [hv])
    rw [neg_dotProduct, dotProduct_comm u] at h
    linarith
  have hleft : N * J ι ℝ = -vecMulVec w w := by
    rw [show N = vecMulVec w u from rfl, vecMulVec_mul, hv, vecMulVec_neg]
  have hright : J ι ℝ * Nᵀ = vecMulVec w w := by
    rw [show N = vecMulVec w u from rfl, transpose_vecMulVec, mul_vecMulVec]
  have hcross : vecMulVec w w * Nᵀ = 0 := by
    rw [show N = vecMulVec w u from rfl, transpose_vecMulVec, vecMulVec_mul_vecMulVec,
        hzero, zero_smul, vecMulVec_zero]
  rw [SymplecticGroup.mem_iff]
  change (1 + t • N) * J ι ℝ * (1 + t • N)ᵀ = _
  rw [transpose_add, transpose_one, transpose_smul, Matrix.add_mul, Matrix.one_mul,
    Matrix.smul_mul, hleft, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    Matrix.add_mul, hright, Matrix.smul_mul, Matrix.neg_mul, hcross]
  simp

theorem move_apply (u v : Label ι) (t : ℝ) :
    move u t *ᵥ v = v + t • ((u ⬝ᵥ v) • (J ι ℝ *ᵥ u)) := by
  rw [move, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul]

theorem move_changes {G : Form ι} (hG : G ∈ model ι) {u : Label ι} (hu : u ≠ 0) :
    ∃ t, (move u t)ᵀ * G * move u t ≠ G := by
  by_contra! h
  have hJ : J ι ℝ *ᵥ u ≠ 0 := by
    intro hz
    have hh := congrArg ((J ι ℝ).mulVec) hz
    rw [mulVec_mulVec, J_squared, neg_mulVec, one_mulVec, mulVec_zero] at hh
    exact hu (neg_eq_zero.mp hh)
  let z := (u ⬝ᵥ u) • (J ι ℝ *ᵥ u)
  have hn : z ≠ 0 := smul_ne_zero (mt dotProduct_self_eq_zero.mp hu) hJ
  have ht (t : ℝ) : energy (u + t • z) G = energy u G := by
    have e := energy_congr (A := G) (move u t) u
    rw [h, move_apply] at e
    exact e.symm
  have hp := ht 1
  have hm := ht (-1)
  simp only [energy, pair_add_l, pair_add_r, pair_smul_l, pair_smul_r] at hp hm
  linarith [pair_pos hG.1 hn]

/-- A closed fibre of finitely many energy readings. -/
structure Fibre (s : Set (Form ι)) : Prop where
  closed : IsClosed s
  inside : s ⊆ model ι
  labels : ∃ V : Finset (Label ι), ∀ G ∈ s, ∀ H ∈ model ι,
    H ∈ s ↔ ∀ v ∈ V, energy v H = energy v G

theorem Fibre.step (h : Fibre s) (w : Label ι) (a : ℝ) : Fibre {G ∈ s | energy w G = a} := by
  classical
  obtain ⟨V, hV⟩ := h.labels
  refine ⟨h.closed.inter (isClosed_eq (continuous_iff_continuousAt.mpr
    fun G => (analytic_energy w G).continuousAt) continuous_const), fun _ hG => h.inside hG.1,
    insert w V, ?_⟩
  intro G hG H hH
  simp only [mem_ofPred_eq, hV G hG.1 H hH, Finset.forall_mem_insert, hG.2, and_comm]

def cost (V : Finset (Label ι)) (G : Form ι) := ∑ v ∈ V, energy v G

omit [DecidableEq ι] in
theorem cost_cont (V : Finset (Label ι)) : Continuous (cost V) :=
  continuous_finsetSum _ fun v _ => continuous_iff_continuousAt.mpr
    fun G => (analytic_energy v G).continuousAt

omit [DecidableEq ι] in
theorem cost_smul (V : Finset (Label ι)) (t : ℝ) (G : Form ι) :
    cost V (t • G) = t * cost V G := by
  simp only [cost, energy, pair, smul_mulVec, dotProduct_smul, smul_eq_mul, Finset.mul_sum]

theorem coercive (V : Finset (Label ι))
    (span : ∀ u : Label ι, (∀ v ∈ V, u ⬝ᵥ v = 0) → u = 0) :
    ∃ c > (0 : ℝ), ∀ H : Form ι, H.PosSemidef → c * ‖H‖ ≤ cost V H := by
  let K := Metric.sphere (0 : Form ι) 1 ∩ {A | A.PosSemidef}
  have hk : IsCompact K := (isCompact_sphere _ _).inter_right isClosed_setOfPred_posSemidef
  have hpos (A : Form ι) (ha : A ∈ K) : 0 < cost V A := by
    have h0 : ∀ v ∈ V, 0 ≤ energy v A := by
      intro v _
      simpa only [energy, pair, star_trivial] using ha.2.dotProduct_mulVec_nonneg v
    refine lt_of_le_of_ne (Finset.sum_nonneg h0) ?_
    intro he
    have hv := (Finset.sum_eq_zero_iff_of_nonneg h0).mp he.symm
    have hz : A = 0 := by
      ext i j
      have heq : A i = 0 := by
        apply span
        intro v ht
        have hx : A *ᵥ v = 0 := ha.2.dotProduct_mulVec_zero_iff.mp
          (by simpa [energy, pair] using hv v ht)
        exact congrFun hx i
      exact congrFun heq j
    have := ha.1
    simp [hz] at this
  obtain ⟨c, hc, hb⟩ := hk.exists_forall_le' (cost_cont V).continuousOn hpos
  refine ⟨c, hc, fun A hA => ?_⟩
  by_cases ha : A = 0
  · simp [ha, cost, energy, pair]
  have hp := norm_pos_iff.mpr ha
  have h := hb (‖A‖⁻¹ • A) ⟨by
    rw [Metric.mem_sphere, dist_zero_right]
    simpa using norm_smul_inv_norm (𝕜 := ℝ) ha, hA.smul (inv_pos.mpr hp).le⟩
  rw [cost_smul, ← div_eq_inv_mul, le_div_iff₀ hp] at h
  exact h


/-- A positive-dimensional transcript fibre cannot be resolved with one more energy. -/
theorem fails (h : Fibre s) (hs : Regular.Rich 1 s) (w : Label ι) :
    ¬ InjOn (energy w) s := by
  classical
  intro hin
  obtain ⟨G, hG⟩ := hs.1
  obtain ⟨V, hV⟩ := h.labels
  by_cases hw : w ∈ V
  · apply hs.not_singleton
    exact fun x hx y hy => hin hx hy ((hV y hy x (h.inside hx)).mp hx w hw)
  by_cases hspan : ∀ u : Label ι, (∀ v ∈ insert w V, u ⬝ᵥ v = 0) → u = 0
  · obtain ⟨c, hc, hb⟩ := coercive (insert w V) hspan
    let K := {H ∈ s | energy w H ≤ energy w G}
    have hwc : Continuous (energy w) :=
      continuous_iff_continuousAt.mpr fun H => (analytic_energy w H).continuousAt
    have hK : IsCompact K := by
      apply (isCompact_closedBall 0 ((energy w G + cost V G) / c)).of_isClosed_subset
        (h.closed.inter (isClosed_le hwc continuous_const))
      intro H hH
      have hm := h.inside hH.1
      have he : cost V H = cost V G :=
        Finset.sum_congr rfl ((hV G hG H hm).mp hH.1)
      have hbound := hb H hm.1.posSemidef
      rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hc, mul_comm]
      apply hbound.trans
      unfold cost
      rw [Finset.sum_insert hw, show ∑ v ∈ V, energy v H = cost V G from he]
      exact add_le_add_left hH.2 _
    obtain ⟨H, hH, hmin⟩ := hK.exists_isMinOn ⟨G, hG, le_rfl⟩ hwc.continuousOn
    apply (hs.2 H hH.1).no_min hH.1 hwc.continuousOn hin
    intro Y hY
    rcases le_total (energy w Y) (energy w G) with hi | hi
    · exact hmin (show Y ∈ K from ⟨hY, hi⟩)
    · exact hH.2.trans hi
  · push Not at hspan
    obtain ⟨u, hu, hne⟩ := hspan
    obtain ⟨t, ht⟩ := move_changes (h.inside hG) hne
    have hT := congruence (h.inside hG) (move_mem u t)
    have he (v) (hv : v ∈ insert w V) :
        energy v ((move u t)ᵀ * G * move u t) = energy v G := by
      rw [energy_congr, move_apply, hu v hv, zero_smul, smul_zero, add_zero]
    have hm := (hV G hG _ hT).mpr (fun v hv => he v (Finset.mem_insert_of_mem hv))
    exact ht (hin hm hG (he w (Finset.mem_insert_self ..)))

end Last

variable {ι : Type} [Fintype ι] [LinearOrder ι] [Nonempty ι]

omit [LinearOrder ι] in
theorem budget_pos : 0 < budget ι := by
  unfold budget
  exact Nat.mul_pos Fintype.card_pos (Nat.succ_pos _)

/-- The lower bound permits arbitrary real labels and arbitrary dependence on prior answers. -/
theorem energy_lower : ¬ Solves (energy (ι := Phase ι)) id (budget ι) (model ι) := by
  have h : Last.Fibre (model ι) := by
    refine ⟨model_closed, Subset.rfl, ∅, ?_⟩
    intro G _ H hH
    simp [hH]
  have hp : 0 < budget ι := budget_pos
  generalize he : budget ι = n
  have hr := model_rich (ι := ι)
  rw [he] at hr hp
  cases n with
  | zero => omega
  | succ n =>
    exact Regular.last_bound Last.Fibre (fun _ h => h.step) (fun _ h => Last.fails h) h hr
      (fun v G _ => analytic_energy v G)

/-- Fewer than d analytic scalar queries cannot suffice. -/
theorem analytic_lower {Q : Type} {read : Q → Form ι → ℝ}
    (ha : ∀ q, AnalyticOnNhd ℝ (read q) (model ι)) :
    ¬ Solves read id (budget ι - 1) (model ι) := by
  apply Regular.dimension_bound _ ha
  rw [Nat.sub_add_cancel (budget_pos (ι := ι))]
  exact model_rich

end SymplecticTomography

