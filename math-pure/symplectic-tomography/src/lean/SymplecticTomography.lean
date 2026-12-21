import SymplecticTomography.Correspondence

/-! Sharp query budgets on a common model.
The full import adds the longer Gaussian analysis, worked examples
and the integer certificates with their stability estimates. -/
open Set

namespace SymplecticTomography

variable {ι : Type} [Fintype ι] [LinearOrder ι] [Nonempty ι]

theorem budgets (n : ℕ) :
    (Solves integerEnergy id n (model ι) ↔ budget ι + 1 ≤ n) ∧
    (Solves singleRank id n (model ι) ↔ budget ι + 1 ≤ n) ∧
    (Solves Axes.observe id n (model ι) ↔ budget ι ≤ n) ∧
    (Solves Original.observe normalized n (model ι) ↔ Fintype.card ι ^ 2 ≤ n) ∧
    (Solves WithSums.observe id n (model ι) ↔ budget ι ≤ n) :=
  ⟨energy_optimal n, single_optimal n, Axes.optimal n, original_optimal n, sum_optimal n⟩

theorem marked_budgets {W U V : Type} (m : Marking ι W U V) (n : ℕ) :
    (Solves (fun q : Grid (Phase ι) => m.reply (.cut (realLabel q))) gram n univ ↔
      budget ι + 1 ≤ n) ∧
    (Solves (fun q => m.reply (Axes.label q)) gram n univ ↔ budget ι ≤ n) ∧
    (Solves (fun q : Original.Query ι => m.reply (.meet (axis q.1) (axis q.2)))
        (normalized ∘ gram) n univ ↔ Fintype.card ι ^ 2 ≤ n) ∧
    (Solves (fun q : WithSums.Query (Phase ι) =>
      m.reply (.meet (WithSums.label q.1) (WithSums.label q.2))) gram n univ ↔ budget ι ≤ n) :=
  ⟨m.cuts n, Axes.marked m n, m.original n, m.sums n⟩

#print axioms budgets
#print axioms marked_budgets
#print axioms energy_lower
#print axioms energy_upper
#print axioms real_optimal
#print axioms fixed_bounds
#print axioms rank_lower
#print axioms orbit_iff
#print axioms Mixed.global_coordinates
#print axioms Quadratic.attained
#print axioms frequency_recovery

end SymplecticTomography
