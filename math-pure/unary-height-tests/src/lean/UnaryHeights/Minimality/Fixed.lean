module

public import UnaryHeights.Minimality.IndexLaw

@[expose] public section

noncomputable section
namespace MinimalSystems
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem MarkedSystem MarkedSystem.LocalCore Function
variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
set_option maxHeartbeats 1600000

def Unchanged : Prop :=
  ∀ i [Fintype i], Bijective ((inclusion A p).app i) ∧
    ∀ X, ((inclusion A p).app i X ∈ (place A p).L i ↔ X ∈ (place (Domain.reduce A) p).L i) ∧
      ((inclusion A p).app i X ∈ (place A p).C i ↔ X ∈ (place (Domain.reduce A) p).C i)

theorem fixed_iff : Domain.NoSmaller A p ↔ Unchanged A p := by
  constructor
  · intro m i _
    have c (j : Type) [Fintype j] : ((place A p).C j : Set ((place A p).Sub j)) ⊆ Domain.parts (small A p) j := by
      rw [← (m.1 (LocalCore.least A p) j).2]
      exact (Domain.least (small A p)).contains j
    let D : Domain.Family (place A p) :=
      ⟨Domain.parts (small A p),(Domain.least (small A p)).linear,c,(Domain.least (small A p)).closed⟩
    refine ⟨⟨Domain.inject _,fun X => ?_⟩,fun X => ?_⟩
    · have h : X ∈ D.parts i := by rw [m.2 D i]; trivial
      exact ⟨Domain.pack (small A p) X h,rfl⟩
    · rw [← (m.1 (LocalCore.least A p) i).1,← (m.1 (LocalCore.least A p) i).2]
      exact ⟨Iff.rfl,Iff.rfl⟩
  · intro fixp
    constructor
    · intro R i _
      obtain ⟨l,c⟩ := LocalCore.minimal A p R i
      constructor
      · refine le_antisymm (R.small i) fun X h => ?_
        obtain ⟨Y,rfl⟩ := (fixp i).1.2 X
        exact l (((fixp i).2 Y).1.mp h)
      · refine le_antisymm (R.inside i) fun X h => ?_
        obtain ⟨Y,rfl⟩ := (fixp i).1.2 X
        exact c (((fixp i).2 Y).2.mp h)
    · intro D i _
      let H : Domain.Family (small A p) :=
        ⟨D.parts,D.linear,fun j _ _ h => D.contains j ((LocalCore.least A p).inside j h),D.closed⟩
      refine Set.eq_univ_of_forall fun X => ?_
      obtain ⟨Y,rfl⟩ := (fixp i).1.2 X
      exact Set.mem_iInter.mp (Domain.mem (small A p) Y) H

theorem idempotent : Unchanged (Domain.reduce A) p :=
  (fixed_iff _ p).mp (Domain.minimal_local A p)

end MinimalSystems
