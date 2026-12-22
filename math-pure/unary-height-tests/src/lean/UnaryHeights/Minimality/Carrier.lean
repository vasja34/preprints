module

public import UnaryHeights.Minimality.Lattices

@[expose] public section

noncomputable section
namespace MinimalSystems
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem RankComparison

-- Every interval of positive measured lengths forces a strictly smaller subspace.
theorem infinite_step {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
    (F : ℝ → M.Sub Unit) (a : Antitone F)
    (sizes : ∀ r : ℝ, 0 < r → r < 1 → ∃ t, rank (M:=M) (F t) = r)
    (t : ℝ) (h : 0 < rank (M:=M) (F t)) :
    ¬ FiniteDimensional K (F t).1 := by
  classical
  intro fin
  let D (n : ℕ) := ∃ s, F s ≤ F t ∧ 0 < rank (M:=M) (F s) ∧ Module.finrank K (F s).1 = n
  have pos : ∃ n, D n := ⟨_,t,le_rfl,h,rfl⟩
  obtain ⟨s,small,hs,r⟩ := Nat.find_spec pos
  let l := min (rank (M:=M) (F s)) 1 / 2
  have hl : 0 < l := half_pos (lt_min hs zero_lt_one)
  have cut := half_lt_self (lt_min hs zero_lt_one)
  obtain ⟨u,hu⟩ := sizes l hl (cut.trans_le (min_le_right _ _))
  have less : rank (M:=M) (F u) < rank (M:=M) (F s) :=
    hu.trans_lt (cut.trans_le (min_le_left _ _))
  have step : F u < F s := by
    have non : ¬ F s ≤ F u := fun k => less.not_ge (strict_mono_rank.monotone k)
    exact lt_of_le_not_ge (a (le_of_not_ge fun k => non (a k))) non
  let _ : FiniteDimensional K (F s).1 := Submodule.finiteDimensional_of_le
    (show (F s).1 ≤ (F t).1 from small)
  have lt := Submodule.finrank_lt_finrank_of_lt (show (F u).1 < (F s).1 from step)
  have minrank : Nat.find pos ≤ Module.finrank K (F u).1 :=
    Nat.find_min' pos ⟨u,step.le.trans small,hu.symm ▸ hl,rfl⟩
  exact lt.not_ge (r.trans_le minrank)

theorem infinite_half (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    ¬ FiniteDimensional ℚ ((A.F path).step 0).1 ∧
    ¬ FiniteDimensional (AlgebraicClosureZMod p) (A.red p ((A.F path).step 0)).1 := by
  have h (r : ℝ) (hr : 0 < r) (ht : r < 1) := (all_sizes r hr ht).imp fun _ e => e A
  refine ⟨infinite_step (M:=A.M) (A.F path).step (A.F path).anti h 0 ?_,
    infinite_step (M:=(A.res p).M) (fun t => A.red p ((A.F path).step t))
      ((A.red p).monotone.comp_antitone (A.F path).anti) ?_ 0 ?_⟩
  · rw [(same_half A p).1]; norm_num
  · intro r hr ht
    obtain ⟨t,e⟩ := h r hr ht
    exact ⟨t,(A.rank_red p _).trans e⟩
  · rw [(same_half A p).2.2]; norm_num

theorem infinite_carriers (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    ¬ FiniteDimensional ℚ A.M.W ∧ ¬ FiniteDimensional (AlgebraicClosureZMod p) (A.res p).M.W := by
  constructor
  · intro fin
    exact (infinite_half A p).1 inferInstance
  · intro fin
    exact (infinite_half A p).2 inferInstance

end MinimalSystems
