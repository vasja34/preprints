import SymplecticTomography.Marked
import SymplecticTomography.AnalyticColumns
import SymplecticTomography.Branches
import SymplecticTomography.Secants

/-! The fixed energy bracket and its interpretation for labelled sources. -/
noncomputable section
open Matrix Set Real
open scoped Matrix.Norms.Operator

namespace SymplecticTomography
variable {ι : Type} [Fintype ι] [LinearOrder ι] {G H : Form ι}

namespace Quadratic

def partners (i : ι) := unitLabel (Ix i) + unitLabel (Iy i)
def longer (ι : Type) [Fintype ι] [LinearOrder ι] := initial ι ++ schedule partners

theorem longer_length : (longer ι).length = budget ι + Fintype.card ι := by
  rw [longer,List.length_append,initial_length,schedule_length]

theorem longer_fixed : Fixed integerEnergy id (model ι) (longer ι) := by
  intro G hg H hh he
  have h₁ := initial_data hg hh (fun q hq => he q (List.mem_append_left _ hq))
  obtain ⟨ha,hy,hm⟩ := h₁
  apply code_unique hg hh ha
  intro j i hij
  have hp : G (Ix i) (Iy j) = H (Ix i) (Iy j) := by
    rcases hij.eq_or_lt with rfl | h
    · have hd := he (partners i) (List.mem_append_right _ (in_schedule partners i))
      have hx : G (Ix i) (Ix i) = H (Ix i) (Ix i) :=
        congrArg (fun A : Sq ι => A i i) ha
      simp only [partners,integerEnergy,real_add,real_unit,energy_add (symmetric hg.1),
        energy_add (symmetric hh.1),energy_axis,pair_axis,hx,hy] at hd
      linarith
    exact hm i j h
  change G (Ix i) (Iy j) / √(G (Iy j) (Iy j)) = H (Ix i) (Iy j) / √(H (Iy j) (Iy j))
  rw [hp,hy]

theorem longer_cuts : Fixed singleRank id (model ι) (longer ι) := by
  intro G hg H hh he
  exact longer_fixed _ hg _ hh fun q hq =>
    (tail_inj (pair_nonneg hg.1 _) (pair_nonneg hh.1 _)).mp (he q hq)

end Quadratic

/-- With a marked torus source the dual quadratic symbol has the same
energy. This is the matrix identity only. -/
theorem frequency (hg : G ∈ model ι) (v : Label ι) :
    energy ((2*π) • (J ι ℝ *ᵥ v)) G⁻¹ = 4*π^2 * energy v G := by
  have hh : energy (J ι ℝ *ᵥ v) G⁻¹ = energy v G := by
    rw [← energy_congr, ← Certificate.turn_inv hg]
    exact congrArg (energy v) (Certificate.turn_twice G)
  rw [energy,pair_smul_l,pair_smul_r,← energy,hh]
  ring

theorem frequency_recovery {Z : Type} (target : Z → Form ι) (s : Set Z)
    (hm : ∀ z ∈ s, target z ∈ model ι)
    (read : Grid (Phase ι) → Z → ℝ)
    (hr : ∀ v z, z ∈ s → read v z = 4*π^2 * integerEnergy v (target z)) :
    Solves read target (budget ι+1) s := by
  have h : Solves (fun q => integerEnergy q ∘ target) (id ∘ target) (budget ι+1) s :=
    energy_upper.pullback target fun z hz => hm z hz
  apply h.simulate
  refine fun q => ⟨q,fun x hx y hy he => ?_⟩
  rw [hr _ _ hx,hr _ _ hy] at he
  exact mul_left_cancel₀ (by positivity : 4*π^2 ≠ 0) he

theorem real_optimal [Nonempty ι] (n : ℕ) :
    Solves (energy (ι := Phase ι)) id n (model ι) ↔ budget ι+1 ≤ n := by
  constructor
  · intro h
    by_contra! hn
    exact energy_lower (h.extend (Nat.le_of_lt_succ hn))
  · intro h
    exact ((energy_optimal (ι := ι) n).mpr h).simulate fun q =>
      ⟨realLabel q,fun _ _ _ _ he => he⟩

theorem arbitrary_entries [Nonempty ι] (n : ℕ) :
    Solves (fun q : Phase ι × Phase ι => fun G : Form ι => G q.1 q.2)
      id n (model ι) ↔ budget ι ≤ n := by
  let entry := fun q : Phase ι × Phase ι => fun G : Form ι => G q.1 q.2
  constructor
  · intro h
    by_contra! hn
    apply analytic_lower (ι := ι) (read := entry) (fun q _ _ => at_entry analyticAt_id _ _)
    exact h.extend (by omega)
  · intro h
    let a := fun p : Up ι => (Sum.inl (β := ι) p.val.1,Sum.inl (β := ι) p.val.2)
    let b := fun p : Up ι => (Sum.inl (β := ι) p.val.1,Sum.inr (α := ι) p.val.2)
    have hp : Fixed entry id (model ι) (schedule a ++ schedule b) := by
      intro X hx Y hy he
      have ha : X.toBlocks₁₁ = Y.toBlocks₁₁ :=
        upper_ext (symmetric (leading_pos hx)) (symmetric (leading_pos hy))
          fun i j hij => he _ (List.mem_append_left _ (in_schedule a ⟨(i,j),hij⟩))
      have hm (i j : ι) (hij : i ≤ j) : X (.inl i) (.inr j) = Y (.inl i) (.inr j) :=
        he _ (List.mem_append_right _ (in_schedule b ⟨(i,j),hij⟩))
      change X = Y
      obtain ⟨A,S,T,hA,hS,hT,rfl,rfl⟩ := model_pair hx hy ha
      suffices S = T by rw [this]
      apply symmetric_agree hS hT
      intro j ht
      apply principal_unique hA (I := headSet j)
      · exact fun i hi => ht i (lt_of_not_ge (mt mem_head.mpr hi))
      · intro i hi
        rw [← mixed_entry, ← mixed_entry]
        exact hm i j (mem_head.mp hi)
    apply hp.solves.extend
    rwa [List.length_append,schedule_length,schedule_length,← two_mul,up_card]

end SymplecticTomography
