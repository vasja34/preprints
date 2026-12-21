import SymplecticTomography.Design1
import SymplecticTomography.Design2
import SymplecticTomography.Design3
import SymplecticTomography.Design4

/-! Optimal fixed counts in the four certified dimensions. -/
noncomputable section
open SymplecticTomography.Certificate.IntegerTest

namespace SymplecticTomography

theorem small_design (g : ℕ) (h₁ : 1 ≤ g) (h₄ : g ≤ 4) :
    ∃ qs : List (Grid (Phase (Fin g))), qs.length = budget (Fin g) + 1 ∧
      Fixed integerEnergy id (model (Fin g)) qs ∧ Fixed singleRank id (model (Fin g)) qs := by
  have use {g n : ℕ} {L : List (List ℤ)} {a b : ℝ} (h : certified g n L a b) :
      ∃ qs : List (Grid (Phase (Fin g))), qs.length = budget (Fin g) + 1 ∧
        Fixed integerEnergy id (model (Fin g)) qs ∧ Fixed singleRank id (model (Fin g)) qs :=
    ⟨_,h.1,h.2.1,h.2.2.1⟩
  interval_cases g
  · exact use Certificate.Design1.result
  · exact use Certificate.Design2.result
  · exact use Certificate.Design3.result
  · exact use Certificate.Design4.result

theorem small_optimal (g n : ℕ) (h₁ : 1 ≤ g) (h₄ : g ≤ 4) :
    (∃ qs : List (Grid (Phase (Fin g))), qs.length ≤ n ∧
      Fixed integerEnergy id (model (Fin g)) qs ∧ Fixed singleRank id (model (Fin g)) qs) ↔
        g * (g+1) + 1 ≤ n := by
  have : NeZero g := ⟨by omega⟩
  constructor
  · rintro ⟨qs,hn,he,_⟩
    simpa [budget] using (energy_optimal (ι := Fin g) n).mp (he.solves.extend hn)
  · intro hn
    obtain ⟨qs,hq,he⟩ := small_design g h₁ h₄
    exact ⟨qs,by simpa [hq,budget] using hn,he⟩

end SymplecticTomography
