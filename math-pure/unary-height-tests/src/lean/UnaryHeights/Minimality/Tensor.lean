module

public import UnaryHeights.Minimality.Product

@[expose] public section

noncomputable section
namespace MinimalSystems.Products
open RankComparison.Cycle Function TensorProduct
variable {X Y : Type} (f : X → X) (x : X) (g : Y → Y) (y : Y)
variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Algebra (ZMod p) L] [CharP L p]
variable {I : Type} [Fintype I] (u : Module.Basis I (ZMod p) (R f x p L))
    (w : Module.Basis I L (Orbit f x → L))
    (e : ∀ i a, w i a = eval f x p L a (u i))

include e in
theorem expansion (c : I → L) (a : Orbit f x) :
    w.equivFun.symm c a = ∑ i, c i * eval f x p L a (u i) := by
  simp only [Module.Basis.equivFun_symm_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,e]

include e in
theorem unique_coeff :
    Injective (external f x g y p L) := by
  intro s t h
  obtain ⟨v,rfl⟩ := decompose f x g y p L u s
  obtain ⟨z,rfl⟩ := decompose f x g y p L u t
  have same (b : Orbit g y) : (fun i => eval g y p L b (v i)) =
      (fun i => eval g y p L b (z i)) := by
    apply w.equivFun.symm.injective
    funext a
    rw [expansion f x p L u w e,expansion f x p L u w e,← columns,← columns,h]
  have k : v = z := by
    funext i
    apply Subtype.ext
    funext b
    exact congrFun (same b) i
  rw [k]

include e in
theorem descent (d : 0 < period f x) :
    Surjective (external f x g y p L) := by
  intro t
  let c (b : Orbit g y) := w.equivFun (fun a => value f x g y p L a b t)
  have col (a : Orbit f x) (b : Orbit g y) :
      (∑ i, c b i * eval f x p L a (u i)) = value f x g y p L a b t := by
    rw [← expansion f x p L u w e]
    unfold c
    rw [LinearEquiv.symm_apply_apply]
  have move (b : Orbit g y) : c (next g y b) = fun i => (c b i)^p := by
    apply w.equivFun.symm.injective
    funext a
    obtain ⟨a,rfl⟩ := (rotation f x d).2 a
    rw [expansion f x p L u w e,expansion f x p L u w e,col]
    have m : value f x g y p L (next f x a) (next g y b) t =
        (value f x g y p L a b t)^p := t.property a b
    rw [m,← col,sum_pow_char]
    simp only [mul_pow,eval_step]
  let v (i : I) : R g y p L := ⟨fun b => c b i,fun b => congrFun (move b) i⟩
  refine ⟨∑ i, u i ⊗ₜ[ZMod p] v i,?_⟩
  apply Subtype.ext
  funext z
  obtain ⟨a,b⟩ := z
  exact (columns f x g y p L u v a b).trans (col a b)

variable [IsAlgClosed L]

-- Only the first orbit has to be periodic.
theorem tensor (d : 0 < period f x) : Bijective (external f x g y p L) := by
  let _ := Fintype.ofEquiv _ (index f x d)
  obtain ⟨b,v,h⟩ := split f x p L d
  exact ⟨unique_coeff f x g y p L b v h,descent f x g y p L b v h d⟩

def tensorEquiv (d : 0 < period f x) :
    R f x p L ⊗[ZMod p] R g y p L ≃ₐ[ZMod p] P f x g y p L :=
  AlgEquiv.ofBijective _ (tensor f x g y p L d)

end MinimalSystems.Products
