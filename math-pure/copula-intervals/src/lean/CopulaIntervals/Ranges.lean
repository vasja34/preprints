module

public import CopulaIntervals.Plans

@[expose] public section

namespace OrderFiftyFour

/- Separate groups keep the kernel's working memory bounded. The input to every
   check is the list of pairs of permutations, without precomputed bounds. -/
def band (a : ℕ) : Bool :=
  (List.range 5).all (fun b => (List.range 55).all (good (a+b)))

set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 12000000
theorem first_band : band 0 = true := by decide +kernel
theorem second_band : band 5 = true := by decide +kernel
theorem third_band : band 10 = true := by decide +kernel
theorem fourth_band : band 15 = true := by decide +kernel
theorem fifth_band : band 20 = true := by decide +kernel
theorem sixth_band : band 25 = true := by decide +kernel
theorem seventh_band : band 30 = true := by decide +kernel
theorem eighth_band : band 35 = true := by decide +kernel
theorem ninth_band : band 40 = true := by decide +kernel
theorem tenth_band : band 45 = true := by decide +kernel
theorem final_band : band 50 = true := by decide +kernel

theorem on_band {a : ℕ} (ok : band a = true)
    (i j : ℕ) (hi : a ≤ i ∧ i < a+5) (hj : j ≤ 54) : good i j = true := by
  have row := List.all_eq_true.mp ok (i-a) (List.mem_range.mpr (by omega))
  have cell := List.all_eq_true.mp row j (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le hi.1] at cell

theorem on_grid {i j : ℕ} (hi : i ≤ 54) (hj : j ≤ 54) : good i j = true := by
  by_cases hfirst : i < 5
  · exact on_band first_band i j (by omega) hj
  by_cases hsecond : i < 10
  · exact on_band second_band i j (by omega) hj
  by_cases hthird : i < 15
  · exact on_band third_band i j (by omega) hj
  by_cases hfourth : i < 20
  · exact on_band fourth_band i j (by omega) hj
  by_cases hfifth : i < 25
  · exact on_band fifth_band i j (by omega) hj
  by_cases hsixth : i < 30
  · exact on_band sixth_band i j (by omega) hj
  by_cases hseventh : i < 35
  · exact on_band seventh_band i j (by omega) hj
  by_cases heighth : i < 40
  · exact on_band eighth_band i j (by omega) hj
  by_cases hninth : i < 45
  · exact on_band ninth_band i j (by omega) hj
  by_cases htenth : i < 50
  · exact on_band tenth_band i j (by omega) hj
  exact on_band final_band i j (by omega) hj

end OrderFiftyFour
