module

-- Semilinear Frobenius on the special carriers.
public import AbsoluteShtuka.Realization.RankTests
public import ArithmeticFoundation.ArakelovDegreeBounds.MapDegreeDefects.KerCongr
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.SubRange

@[expose] public section


/-!
The rank-only Frobenius condition lifts to a well-defined order isomorphism
of the subspaces presented by finite systems of homogeneous equations.
-/
noncomputable section
namespace AbsoluteShtuka.Ranks
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem Matrix

structure Query (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (κ : Type) where
  vars : Type
  eqs : Type
  [fv : Fintype vars]
  [fe : Fintype eqs]
  space : A.M.Sub vars
  out : Matrix κ vars (AlgebraicClosureZMod p)
  eqn : Matrix eqs vars (AlgebraicClosureZMod p)
attribute [instance] Query.fv Query.fe

namespace Query
variable {A : ArithmeticGaussianGeometry} {p : Nat.Primes} {κ : Type} [Fintype κ]

def value (q : Query A p κ) : (A.res p).M.Sub κ :=
  (A.red p q.space ⊓ Sub.comap q.eqn ⊥).map q.out

def combine (q r : Query A p κ) : Query A p κ where
  vars := q.vars ⊕ r.vars
  eqs := q.eqs ⊕ r.eqs
  space := q.space.directSum r.space
  out := fromCols q.out r.out
  eqn := fromBlocks q.eqn 0 0 r.eqn

theorem value_combine (q r : Query A p κ) : (q.combine r).value = q.value ⊔ r.value := by
  unfold value
  change ((A.red p (q.space.directSum r.space)) ⊓ Sub.comap (fromBlocks q.eqn 0 0 r.eqn) ⊥).map (fromCols q.out r.out) = _
  rw [A.red_directSum, MatrixDegreeCalculus.direct_sum_inf_ker_blocks, Sub.direct_sum_submodules_identity]

def twist (q : Query A p κ) : Query A p κ :=
  { q with out := q.out.map (· ^ p.val), eqn := q.eqn.map (· ^ p.val) }

omit [Fintype κ] in
theorem onto : Function.Surjective (twist (A := A) (p := p) (κ := κ)) := by
  intro q
  have : Fact p.val.Prime := ⟨p.property⟩
  let e := frobeniusEquiv (AlgebraicClosureZMod p) p.val
  refine ⟨{ q with out := q.out.map e.symm, eqn := q.eqn.map e.symm }, ?_⟩
  have inv {I J : Type} (t : Matrix I J (AlgebraicClosureZMod p)) :
      (t.map e.symm).map (· ^ p.val) = t := by
    ext i j
    exact e.apply_symm_apply (t i j)
  simp only [twist, inv]

omit [Fintype κ] in
theorem twist_combine (q r : Query A p κ) :
    (q.combine r).twist = q.twist.combine r.twist := by
  simp only [combine, twist, fromCols_map, fromBlocks_map,
    Matrix.map_zero (fun x : AlgebraicClosureZMod p => x ^ p.val) (zero_pow p.property.ne_zero)]
  rfl

variable (h : FixedRanks A)
include h

theorem rank (q : Query A p κ) :
    ArithmeticProofFramework.FiniteMassSubmoduleSystem.rank (M := (A.res p).M) q.twist.value = ArithmeticProofFramework.FiniteMassSubmoduleSystem.rank (M := (A.res p).M) q.value := by
  unfold value
  rw [sub_eq_matrix, sub_eq_matrix]
  have eq := h p (fromRows q.out q.eqn) q.space
  rw [fromRows_map] at eq
  exact congrArg₂ (· - ·) eq (h p q.eqn q.space)

theorem join_rank (q r : Query A p κ) :
    ArithmeticProofFramework.FiniteMassSubmoduleSystem.rank (M := (A.res p).M) (q.twist.value ⊔ r.twist.value) =
    ArithmeticProofFramework.FiniteMassSubmoduleSystem.rank (M := (A.res p).M) (q.value ⊔ r.value) := by
  rw [← value_combine, ← value_combine, ← twist_combine, rank h]

theorem le_iff (q r : Query A p κ) : q.twist.value ≤ r.twist.value ↔ q.value ≤ r.value := by
  have test (x y : (A.res p).M.Sub κ) :
      x ≤ y ↔ ArithmeticProofFramework.FiniteMassSubmoduleSystem.rank (M := (A.res p).M) (x ⊔ y) = ArithmeticProofFramework.FiniteMassSubmoduleSystem.rank (M := (A.res p).M) y := by
    constructor
    · exact fun e => congrArg _ (sup_eq_right.mpr e)
    · intro e
      by_contra hn
      exact (ne_of_lt (strict_mono_rank (M := (A.res p).M)
        (lt_of_le_of_ne le_sup_right (fun z => hn (sup_eq_right.mp z.symm))))) e.symm
  rw [test, test q.value, join_rank h, rank h]

theorem equiv (q r : Query A p κ) : q.twist.value = r.twist.value ↔ q.value = r.value := by
  rw [le_antisymm_iff, le_antisymm_iff (a := q.value), le_iff h, le_iff h]

theorem distance (q r : Query A p κ) :
    RealValuedLattice.rankDistance (L := (A.res p).M.Sub κ) q.twist.value r.twist.value =
    RealValuedLattice.rankDistance (L := (A.res p).M.Sub κ) q.value r.value := by
  have e := rank_sup_add_rank_inf (M := (A.res p).M) q.twist.value r.twist.value
  rw [join_rank h, rank h, rank h] at e
  simp only [RealValuedLattice.rankDistance, sub_card_eq, join_rank h]
  linarith [rank_sup_add_rank_inf (M := (A.res p).M) q.value r.value]

abbrev Core (B : ArithmeticGaussianGeometry) (l : Nat.Primes) (J : Type) [Fintype J] :=
  Set.range (value (A := B) (p := l) (κ := J))

def point (q : Query A p κ) : Core A p κ := ⟨q.value, q, rfl⟩

def frob (x : Core A p κ) : Core A p κ :=
  point (Classical.choose x.property).twist

theorem apply_point (q : Query A p κ) :
    frob (point q) = point q.twist := by
  apply Subtype.ext
  exact (equiv h _ q).mpr (Classical.choose_spec (point q).property)

omit h in
theorem presentation (x : Core A p κ) : ∃ q : Query A p κ, point q = x := by
  exact ⟨_, Subtype.ext (Classical.choose_spec x.property)⟩

theorem action : ∃! f : Core A p κ ≃o Core A p κ, ∀ q, f (point q) = point q.twist := by
  have hh : ∀ x y : Core A p κ, frob x ≤ frob y ↔ x ≤ y := by
    intro x y
    obtain ⟨q,rfl⟩ := presentation x
    obtain ⟨r,rfl⟩ := presentation y
    rw [apply_point h, apply_point h]
    exact le_iff h q r
  have sur : Function.Surjective (frob (A := A) (p := p) (κ := κ)) := by
    intro x
    obtain ⟨q,rfl⟩ := presentation x
    obtain ⟨r,rfl⟩ := onto q
    exact ⟨point r, apply_point h r⟩
  have inj : Function.Injective (frob (A := A) (p := p) (κ := κ)) := by
    intro x y e
    exact le_antisymm ((hh x y).mp e.le) ((hh y x).mp e.ge)
  refine ⟨⟨Equiv.ofBijective frob ⟨inj, sur⟩, hh _ _⟩, apply_point h, ?_⟩
  intro g hg
  apply OrderIso.ext
  funext x
  obtain ⟨q,rfl⟩ := presentation x
  exact (hg q).trans (apply_point h q).symm

#print axioms value_combine
#print axioms onto
#print axioms rank
#print axioms equiv
#print axioms distance
#print axioms action
end Query
end AbsoluteShtuka.Ranks

namespace AbsoluteShtuka.Ranks
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.RealValuedLattice

theorem not_dense (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (h : HasSymmetry A p) :
    ∃ x : (A.res p).M.Sub Unit, ∃ ε : ℝ, 0 < ε ∧
      ∀ q : Query A p Unit, ε ≤ rankDistance (L := (A.res p).M.Sub Unit) x q.value := by
  obtain ⟨σ, hσ, _, _, fixed, _, x, hx⟩ := h
  let D := rankDistance (L := (A.res p).M.Sub Unit)
  have pos : 0 < D x (σ.app Unit x) :=
    lt_of_le_of_ne (rank_distance_nonneg _ _) fun e => hx (eq_of_rel_add_rel_eq_zero e.symm).symm
  refine ⟨x, D x (σ.app Unit x) / 2, half_pos pos, ?_⟩
  intro q
  have e : σ.app Unit q.value = q.value := by
    rw [Query.value, Hom.app_map, Hom.app_identity, fixed, Hom.app_comap, Hom.app_eq_bot]
  have m := hσ.rank_distance_app x q.value
  rw [e, sup_comm_inf_comm_eq] at m
  have t := rel_triangle (L := (A.res p).M.Sub Unit) x q.value (σ.app Unit x)
  rw [m] at t
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by rw [mul_two]; exact t)

#print axioms not_dense
end AbsoluteShtuka.Ranks
