module

public import AbsoluteShtuka.Realization.Nucleus

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Realization
open AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Query ArithmeticProofFramework UniformSpace
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric

variable {A : ArithmeticGaussianGeometry} {p : Nat.Primes} {ι : Type} [Fintype ι]
abbrev C (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (ι : Type) [Fintype ι] := Completion (Core A p ι)

def realize : C A p ι → (A.res p).M.Sub ι :=
  Completion.extension (fun z : Core A p ι => z.val)

theorem iso_real : Isometry (realize (A := A) (p := p) (ι := ι)) :=
  (show Isometry (fun z : Core A p ι => z.val) from fun _ _ => rfl).completion_extension

theorem realize_coe (x : Core A p ι) : realize (x : C A p ι) = x.val :=
  Completion.extension_coe (show Isometry (fun z : Core A p ι => z.val)
    from fun _ _ => rfl).uniformContinuous x

theorem closure_eq : Set.range (realize (A := A) (p := p) (ι := ι)) = closure (Core A p ι) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    refine Completion.induction_on (p := fun y : C A p ι => realize y ∈ closure (Core A p ι))
      x (isClosed_closure.preimage (iso_real (A:=A) (p:=p) (ι:=ι)).continuous) ?_
    intro z
    rw [realize_coe]
    exact subset_closure z.property
  · refine closure_minimal ?_ (iso_real (A:=A) (p:=p) (ι:=ι)).isClosedEmbedding.isClosed_range
    exact fun z hz => ⟨(⟨z,hz⟩ : Core A p ι), realize_coe _⟩

def label (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (S : A.M.Sub ι) : Query A p ι := by
  classical
  exact ⟨ι,ι,S,1,0⟩

theorem label_value (S : A.M.Sub ι) : (label A p S).value = A.red p S := by
  classical
  dsimp only [value,label]
  rw [SubmoduleSystem.Sub.comap_submodule_eq_top,inf_top_eq,SubmoduleSystem.Sub.matrix_eq_s]

theorem label_fixed (S : A.M.Sub ι) : (label A p S).twist = label A p S := by
  classical
  simp only [twist,label,Matrix.map_one (fun a : AlgebraicClosureZMod p => a ^ p.val) (zero_pow p.property.ne_zero) (one_pow p.val),
    Matrix.map_zero (fun a : AlgebraicClosureZMod p => a ^ p.val) (zero_pow p.property.ne_zero)]
  rfl

variable (h : FixedRanks A)
def phi (h : FixedRanks A) (p : Nat.Primes) (ι : Type) [Fintype ι] : Equiv.Perm (C A p ι) :=
  let u := (completed_action h p ι).exists.choose_spec
  Equiv.ofBijective _ ⟨u.1.injective,u.2.1⟩

theorem iso_phi : Isometry (phi h p ι) := (completed_action h p ι).exists.choose_spec.1

theorem on_query (q : Query A p ι) :
    phi h p ι (point q) = (point q.twist : C A p ι) :=
  (completed_action h p ι).exists.choose_spec.2.2 q

theorem fixed (S : A.M.Sub ι) :
    ∃ x : C A p ι, realize x = A.red p S ∧ phi h p ι x = x := by
  refine ⟨(point (label A p S) : C A p ι), ?_, ?_⟩
  · rw [realize_coe]
    exact label_value _
  · rw [on_query, label_fixed]

#print axioms iso_real
#print axioms closure_eq
#print axioms label_value
#print axioms label_fixed
#print axioms iso_phi
#print axioms on_query
#print axioms fixed
end AbsoluteShtuka.Realization
