module

public import UnaryHeights.Realization.Orbits
public import UnaryHeights.Comparison.Witness

@[expose] public section

noncomputable section
namespace RankComparison.Cycle
open Function Polynomial
variable {X : Type} (f : X → X) (x : X)

abbrev Orbit := Set.range (fun n : ℕ => f^[n] x)
def atDay (n : ℕ) : Orbit f x := ⟨_,n,rfl⟩
def next (y : Orbit f x) : Orbit f x := ⟨f y.val,by
  obtain ⟨n,h⟩ := y.property
  exact ⟨n+1, (iterate_succ_apply' f n x).trans (congrArg f h)⟩⟩

theorem next_day (n : ℕ) : next f x (atDay f x n) = atDay f x (n+1) :=
  Subtype.ext (iterate_succ_apply' f n x).symm

theorem visits (y : Orbit f x) : ∃ n, atDay f x n = y := by
  obtain ⟨n,h⟩ := y.property
  exact ⟨n,Subtype.ext h⟩

abbrev period := minimalPeriod f x
variable (d : 0 < period f x)
def index (d : 0 < period f x) : Fin (period f x) ≃ Orbit f x := by
  refine Equiv.ofBijective (fun n => atDay f x n.val) ⟨?_,?_⟩
  · intro i j h
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp
      (congrArg Subtype.val h))
  · intro y
    obtain ⟨n,rfl⟩ := visits f x y
    exact ⟨⟨n % period f x,Nat.mod_lt _ d⟩,Subtype.ext iterate_mod_minimalPeriod_eq⟩

variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Algebra (ZMod p) L] [IsAlgClosed L]
abbrev FieldAt := GaloisField p (period f x)
abbrev Points := FieldAt f x p →ₐ[ZMod p] L
def root : Points f x p L := IsAlgClosed.lift
def chart (d : 0 < period f x) : Orbit f x ≃ Points f x p L :=
  (index f x d).symm.trans ((finCongr (GaloisField.finrank p d.ne').symm).trans
    (IntegralRealization.embeddings (root f x p L)))

include d in
theorem coordinate (n : ℕ) : chart f x p L d (atDay f x n) =
    (root f x p L).comp (FiniteField.frobeniusAlgHom (ZMod p) (FieldAt f x p) ^ n) := by
  let j : Fin (period f x) := ⟨n % period f x,Nat.mod_lt _ d⟩
  have e : index f x d j = atDay f x n := Subtype.ext iterate_mod_minimalPeriod_eq
  rw [← e]
  unfold chart
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  change (root f x p L).comp (FiniteField.frobeniusAlgHom (ZMod p) (FieldAt f x p) ^
    (n % period f x)) = _
  have r := pow_mod_orderOf (FiniteField.frobeniusAlgHom (ZMod p) (FieldAt f x p)) n
  rw [FiniteField.orderOf_frobeniusAlgHom,GaloisField.finrank p d.ne'] at r
  rw [r]

include d in
theorem step (y : Orbit f x) (a : FieldAt f x p) :
    chart f x p L d (next f x y) a = (chart f x p L d y a)^p := by
  obtain ⟨n,rfl⟩ := visits f x y
  rw [next_day,coordinate,coordinate]
  simp [pow_succ',FiniteField.coe_frobeniusAlgHom,ZMod.card]

theorem etale : Algebra.Etale (ZMod p) (FieldAt f x p) where
  formallyEtale := Algebra.FormallyEtale.of_isSeparable _ _
  finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance

omit [IsAlgClosed L] in
theorem in_range {F : Type} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (φ : F →ₐ[ZMod p] L) (a : L) (h : a ^ Fintype.card F = a) : ∃ u, φ u = a := by
  classical
  let P : L[X] := Polynomial.X ^ Fintype.card F - Polynomial.X
  have one : 1 < Fintype.card F := Fintype.one_lt_card
  have ne : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero (R := L) one
  have mem (z : L) (e : z ^ Fintype.card F = z) : z ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots ne,IsRoot]
    simp [P,e]
  have sur := Finset.surjOn_of_injOn_of_card_le (s := Finset.univ) (t := P.roots.toFinset)
    φ (fun u _ => mem _ (by rw [← map_pow,FiniteField.pow_card])) φ.injective.injOn
    (P.roots.toFinset_card_le.trans (P.card_roots'.trans (by
      rw [Finset.card_univ];exact (Polynomial.natDegree_X_pow_sub_X (R := L) one).le)))
  obtain ⟨u,_,hu⟩ := sur (mem _ h)
  exact ⟨u,hu⟩

end RankComparison.Cycle
