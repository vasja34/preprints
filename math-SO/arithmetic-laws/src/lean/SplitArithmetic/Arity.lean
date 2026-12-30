import SplitArithmetic.Rules
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Finiteness.Cardinality

/-! A realization uses one quotient map and one integral relation
operator in both tests. Length lands in the cyclic group of order h. -/
namespace SplitArithmetic.Build
open Module Matrix
variable {G A ι : Type} [AddCommGroup G] [AddCommGroup A] [Fintype ι]

abbrev RankSlots (G : Type) [AddCommGroup G] := Fin (finrank ℤ G)

def Generates (L : Submodule ℤ G) :=
  ∃ w : Col (RankSlots G) →ₗ[ℤ] G, w.range = L

def Length (h : ℕ) (L : Submodule ℤ G) :=
  ∃ χ : G →ₗ[ℤ] ZMod h, Function.Surjective χ ∧ L ≤ χ.ker

def Presents (P : ArrayZ ι) (q : Col ι →ₗ[ℤ] G) :=
  Function.Surjective q ∧ q.ker = (relations P).range

def Realizes (P : ArrayZ ι) (q : Col ι →ₗ[ℤ] G) (L : Submodule ℤ G) :=
  Presents P q ∧ Submodule.map q (relations P).ker = L

structure Arity (h : ℕ) (P : ArrayZ ι) : Prop where
  natural : ∀ i j, 0 ≤ P i j
  length : ∀ j, ∑ i, P i j = ↑h+1
  reaches : Joined P

def Distinct (P : ArrayZ ι) := ∀ i j, P i j ≤ 1

omit [Fintype ι] in
theorem descend {q : Col ι →ₗ[ℤ] G} (h : Function.Surjective q)
    (g : Col ι →ₗ[ℤ] A) (u : q.ker ≤ g.ker) :
    ∃ f : G →ₗ[ℤ] A, ∀ x, f (q x) = g x := by
  refine ⟨q.ker.liftQ g u ∘ₗ (q.quotKerEquivOfSurjective h).symm.toLinearMap,fun x => ?_⟩
  rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

theorem rank_count {q : Col ι →ₗ[ℤ] G} (h : Function.Surjective q) :
    finrank ℤ G + finrank ℤ q.ker = Fintype.card ι := by
  rw [← (q.quotKerEquivOfSurjective h).finrank_eq,
    Submodule.finrank_quotient_add_finrank,finrank_pi]

theorem rank_balance {P : ArrayZ ι} {q : Col ι →ₗ[ℤ] G} (e : Presents P q) :
    finrank ℤ (relations P).ker = finrank ℤ G := by
  have g := (relations P).finrank_range_add_finrank_ker
  rw [finrank_pi,← e.2] at g
  have := rank_count e.1
  omega

theorem basis_budget {P : ArrayZ ι} {q : Col ι →ₗ[ℤ] G} {L : Submodule ℤ G}
    (e : Realizes P q L) : Generates L := by
  let b := finBasisOfFinrankEq ℤ (relations P).ker (rank_balance e.1)
  let s := b.equivFun.symm
  refine ⟨q ∘ₗ ((relations P).ker.subtype ∘ₗ s.toLinearMap),?_⟩
  rw [← e.2]
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(s x).val,(s x).property,rfl⟩
  rintro ⟨x,a,rfl⟩
  obtain ⟨z,v⟩ := s.surjective ⟨x,a⟩
  exact ⟨z,show q (s z).val = q x by rw [v]⟩

variable {h : ℕ} {P : ArrayZ ι}

theorem length_change (a : Arity h P) (x : Col ι) :
    size (relations P x) = -(h:ℤ)*size x := by
  have v : size (P *ᵥ x) = ((h:ℤ)+1)*size x := by
    change ∑ i, ∑ j, P i j*x j = ((h:ℤ)+1)*∑ i,x i
    rw [Finset.sum_comm,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul,a.length]
  rw [relations_at, boundary,show size (x-P *ᵥ x) = size x-size (P *ᵥ x) by
      simp [size,Finset.sum_sub_distrib],v]
  ring

def lengthMap (ι : Type) [Fintype ι] (h : ℕ) := weights (fun _ : ι => (1:ZMod h))

theorem length_at (x : Col ι) : lengthMap ι h x = (size x:ZMod h) := by
  change ∑ i, x i • (1:ZMod h) = ↑(∑ i, x i)
  simp [zsmul_eq_mul]

theorem required [Nonempty ι] {q : Col ι →ₗ[ℤ] G} {L : Submodule ℤ G}
    (p : 0 < h) (a : Arity h P) (e : Realizes P q L) : Generates L ∧ Length h L := by
  classical
  have j : q.ker ≤ (lengthMap ι h).ker := by
    rw [e.1.2]
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,length_at,length_change a]
    simp
  obtain ⟨χ,v⟩ := descend e.1.1 _ j
  refine ⟨basis_budget e,χ,?_,?_⟩
  · intro y
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨m,rfl⟩ := ZMod.intCast_surjective y
    exact ⟨q (m • piece i),by rw [v,map_zsmul,lengthMap,weights_single,zsmul_eq_mul,mul_one]⟩
  rw [← e.2]
  rintro _ ⟨x,w,rfl⟩
  have l := length_change a x
  rw [LinearMap.mem_ker.mp w, show size (0:Col ι) = 0 by simp [size]] at l
  have u := (mul_eq_zero.mp l.symm).resolve_left (by omega)
  rw [LinearMap.mem_ker,v,length_at,u,Int.cast_zero]

end SplitArithmetic.Build
