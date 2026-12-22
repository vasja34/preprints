module

public import Borrowing.RankSharp
public import Borrowing.Exercises

@[expose] public section

/-! The degenerate multiplicity and the equal-weight doubling exercise. -/
noncomputable section
namespace Borrowing
open MeasureTheory ProbabilityTheory Real Finset
variable {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

theorem identity_distance (q : ι → ℕ) [∀ j, NeZero (q j)] (w : Catalyst n)
    (hq : ∀ j, q j = 1) : groupDistance q w = 0 := by
  obtain ⟨k,_,hk⟩ := exists_mem_eq_sup' (s:=univ) univ_nonempty (fun j => copiesCost w (q j))
  have he : purePair 1 = uniform 1 := by
    apply Subtype.ext
    funext i
    fin_cases i
    norm_num [purePair,uniform]
  have hc : ∀ (m : ℕ) [NeZero m], m = 1 → copiesCost w m = 0 := by
    intro m hm h
    subst m
    rw [copiesCost,he,cost_self]
  exact hk.trans (hc _ (hq k))

theorem identity_rank {σ E F : Type*} [Fintype σ] [Lattice E] [Lattice F] [OrderBot F]
    {δ : Dimension E} {ε : Dimension F} {v : σ → E → F} {U V : σ → E}
    {a : σ → ι → ℝ} {t : σ → ℝ} {w : Catalyst n} {q : ι → ℕ} [∀ j, NeZero (q j)]
    (hv : ColumnMaps δ ε v) (ha : ∀ i j, 0 ≤ a i j) (hp : Presented δ U V q w a t)
    (hq : ∀ j, q j = 1) : imageRank ε v U = imageRank ε v V := by
  have h := rank_certificate hv ha hp
  simp [certificate,identity_distance q w hq] at h
  exact sub_eq_zero.mp h

theorem flat_certificate (n s : ℕ) [NeZero n] :
    certificate s (copiesCost (flat n) 2) = s/8 := by
  let d := copiesCost (flat n) 2
  have hd := chord_angle (d:=d) (cost_nonneg _ _ _) (cost_le_two _ _ _)
  have hc := overlap_cost (flat n) (purePair 2) (uniform 2)
  rw [flat_overlap] at hc
  have he : 1 - d^2/2 = cos (π/4) := by
    change _ = d^2 at hc
    rw [Nat.cast_ofNat] at hc
    rw [cos_pi_div_four]
    have hs : 1/√2 = √2/2 := by field_simp; rw [sq_sqrt (by norm_num)]
    linarith only [hs,hc]
  have hπ := pi_pos
  rw [he,arccos_cos (by positivity) (by linarith)] at hd
  have h : arcsin (d/2) = π/8 := by linarith only [hd]
  change certificate s d = _
  rw [certificate,h]
  field_simp

theorem flat_test_maximum (n : ℕ) [NeZero n] :
    IsGreatest {d | ∃ a : Unit → Unit → ℝ, (∀ i j, 0 ≤ a i j) ∧
      d ∈ attainableRank Unit (fun _ => 2) (flat n) a} (1/8) := by
  have hm := rank_exact_test Unit (fun _ : Unit => 2) (flat n)
  have hg : groupDistance (fun _ : Unit => 2) (flat n) = copiesCost (flat n) 2 := by
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' (s:=univ) univ_nonempty
      (fun _ : Unit => copiesCost (flat n) 2)
    exact hi
  simpa [hg,flat_certificate] using hm

end Borrowing
