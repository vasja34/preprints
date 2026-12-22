module

public import UnaryHeights.Realization.Absolute
public import UnaryHeights.Realization.Points

@[expose] public section

noncomputable section
namespace IntegralRealization.Orbits
open GaussianModel RankConstruction ArithmeticProofFramework ArithmeticProofFramework.BasisTensorProductTheory Filter Topology Function
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric
variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_period (t : Matrix κ ι (AlgebraicClosureZMod p)) :
    ∃ d : ℕ, 0 < d ∧ ∀ i j, (t i j) ^ (p.val ^ d) = t i j := by
  let : Fact p.val.Prime := ⟨p.2⟩
  let L := AlgebraicClosure (ZMod p.val)
  obtain ⟨F,_,s,-,rfl⟩ := exists_matrix_over_finite_subextension t (⊥ : IntermediateField (ZMod p.val) L)
  let : Finite F := Module.finite_of_finite (ZMod p.val)
  let := Fintype.ofFinite F
  refine ⟨Module.finrank (ZMod p.val) F,Module.finrank_pos,fun i j => ?_⟩
  have h : Fintype.card F = p.val ^ Module.finrank (ZMod p.val) F := by
    rw [Module.card_eq_pow_finrank (K := ZMod p.val),ZMod.card]
  rw [Matrix.map_apply,← map_pow,← h,FiniteField.pow_card]

def conjugate (q : Query omega p ι) (n : ℕ) : Query omega p ι :=
  {q with out := q.out.map (· ^ (p.val ^ n)), eqn := q.eqn.map (· ^ (p.val ^ n))}

theorem iterate_query (q : Query omega p ι) (n : ℕ) :
    (phi p ι)^[n] q.value = (conjugate q n).value := by
  induction n with
  | zero => simp [conjugate]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,phi_query]
    simp [conjugate,Query.twist,pow_succ,← pow_mul,Matrix.map_map,Function.comp_def]
    rfl

theorem periodic (q : Query omega p ι) :
    ∃ d : ℕ, 0 < d ∧ IsPeriodicPt (phi p ι) d q.value := by
  obtain ⟨d,hd,e⟩ := matrix_period (Matrix.fromRows q.out q.eqn)
  have a : q.out.map (· ^ (p.val ^ d)) = q.out := by
    ext i j
    exact e (.inl i) j
  have b : q.eqn.map (· ^ (p.val ^ d)) = q.eqn := by
    ext i j
    exact e (.inr i) j
  refine ⟨d,hd,?_⟩
  change (phi p ι)^[d] q.value = _
  rw [iterate_query,conjugate,a,b]

theorem iso_iter (n : ℕ) : Isometry ((phi p ι)^[n]) := by
  induction n with
  | zero => exact isometry_id
  | succ n ih => exact ih.comp (isometric p ι)

theorem residues (U : Spaces p ι) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ ∀ i j : ℕ, i % d = j % d →
      dist ((phi p ι)^[i] U) ((phi p ι)^[j] U) < ε := by
  obtain ⟨q,hq⟩ := (query_dense p ι).exists_dist_lt U (half_pos he)
  obtain ⟨d,hd,h⟩ := periodic q
  refine ⟨d,hd,fun i j e => ?_⟩
  have a := (iso_iter (p := p) i).dist_eq U q.value
  have b := (iso_iter (p := p) j).dist_eq q.value U
  rw [← h.iterate_mod_apply i, e, h.iterate_mod_apply j] at a
  refine (dist_triangle _ ((phi p ι)^[j] q.value) _).trans_lt ?_
  rw [a,b,dist_comm q.value U]
  exact (add_lt_add hq hq).trans_eq (add_halves ε)

theorem recurrence (U : Spaces p ι) :
    Tendsto (fun n : ℕ => (phi p ι)^[n.factorial] U) atTop (𝓝 U) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d,hd,h⟩ := residues U hε
  filter_upwards [eventually_ge_atTop d] with n hn
  exact h _ 0 ((Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial hd hn)).trans (Nat.zero_mod _).symm)

end IntegralRealization.Orbits
