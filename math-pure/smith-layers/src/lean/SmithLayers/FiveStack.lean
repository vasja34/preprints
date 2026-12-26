module

public import SmithLayers.Translated
public import SmithLayers.FiveSpectrum

@[expose] public section

noncomputable section
namespace SmithLayers.Tensor
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Integral SmithLayers.Measure SmithLayers.Weighted Finset
open scoped ENNReal

set_option synthInstance.maxSize 512

def stackedEntries (k : ℕ) : Positions 4 → ℤ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 10^k) ![5,5,10])

theorem stack_at_five {k : ℕ} (pos : 1 ≤ k) :
    capped (10^k) (entries 4) = stackedEntries k := by
  have t : (10:ℤ) ∣ 10^k := dvd_pow_self _ (by omega)
  have a : (5:ℤ) ∣ 10^k := dvd_trans (by decide : (5:ℤ) ∣ 10) t
  funext i
  rcases i with i|i|i
  · exact Int.gcd_eq_left (by decide : (0:ℤ) ≤ 1) (one_dvd _)
  · change (↑(Int.gcd 0 (10^k)) : ℤ) = 10^k
    rw [Int.gcd_zero_left,Int.natCast_natAbs,abs_of_nonneg (by positivity)]
  · rw [entries,base_five]
    fin_cases i
    · exact Int.gcd_eq_left (by decide : (0:ℤ) ≤ 5) a
    · exact Int.gcd_eq_left (by decide : (0:ℤ) ≤ 5) a
    exact Int.gcd_eq_left (by decide : (0:ℤ) ≤ 10) t

def graphMatrix (k : ℕ) := translated (axis 4) (diagLine 4) (10^k)

theorem graph_smith {k : ℕ} (pos : 1 ≤ k) :
    Smith (graphMatrix k) (padded (Outside 4) Empty (stackedEntries k)) := by
  rw [graphMatrix,← stack_at_five pos]
  exact translated_smith (presented 4) (diagonal_split 4) (quotient_smith (by decide)) _

theorem graph_index {k : ℕ} (pos : 1 ≤ k) :
    (columns (graphMatrix k)).relIndex (saturation (columns (graphMatrix k))) =
      250 * (10^k)^42 := by
  rw [(graph_smith pos).1.index,pad_volume,volume_all]
  obtain ⟨_,_,_,e,_⟩ := cut_five
  simp only [FreeTags,Fintype.card_coe] at e
  simp [stackedEntries,Fintype.prod_sum_type,Fin.prod_univ_three,e,Int.natAbs_pow]
  ring

end SmithLayers.Tensor
