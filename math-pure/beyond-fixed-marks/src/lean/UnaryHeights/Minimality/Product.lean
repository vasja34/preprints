module

public import UnaryHeights.Minimality.Split

@[expose] public section

noncomputable section
namespace MinimalSystems.Products
open RankComparison.Cycle Function TensorProduct
variable {X Y : Type} (f : X → X) (x : X) (g : Y → Y) (y : Y)
variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Algebra (ZMod p) L] [CharP L p]

-- Use the whole product, which can have several Frobenius orbits.
def pairs : Subalgebra (ZMod p) (Orbit f x × Orbit g y → L) where
  carrier := {u | ∀ a b, u (next f x a,next g y b) = (u (a,b))^p}
  mul_mem' := by
    intro a b ha hb s t
    rw [Pi.mul_apply,Pi.mul_apply,ha s t,hb s t,mul_pow]
  add_mem' := by
    intro a b ha hb s t
    rw [Pi.add_apply,Pi.add_apply,ha s t,hb s t,add_pow_char]
  algebraMap_mem' := by
    intro a s t
    change algebraMap (ZMod p) L a = (algebraMap (ZMod p) L a)^p
    rw [← map_pow,ZMod.pow_card]

abbrev P := ↥(pairs f x g y p L)

def left : R f x p L →ₐ[ZMod p] P f x g y p L :=
  (AlgHom.pi (fun a : Orbit f x × Orbit g y => eval f x p L a.1)).codRestrict
    (pairs f x g y p L) (fun u a _ => u.property a)
def right : R g y p L →ₐ[ZMod p] P f x g y p L :=
  (AlgHom.pi (fun a : Orbit f x × Orbit g y => eval g y p L a.2)).codRestrict
    (pairs f x g y p L) (fun u _ b => u.property b)
def external : R f x p L ⊗[ZMod p] R g y p L →ₐ[ZMod p] P f x g y p L :=
  Algebra.TensorProduct.lift (left f x g y p L) (right f x g y p L)
    (fun _ _ => Commute.all _ _)

def value (a : Orbit f x) (b : Orbit g y) : P f x g y p L →ₐ[ZMod p] L :=
  (Pi.evalAlgHom (ZMod p) (fun _ => L) (a,b)).comp (pairs f x g y p L).val

theorem product_value (u : R f x p L) (v : R g y p L) (a : Orbit f x) (b : Orbit g y) :
    value f x g y p L a b (external f x g y p L (u ⊗ₜ[ZMod p] v)) =
    eval f x p L a u * eval g y p L b v := by
  rw [external,Algebra.TensorProduct.lift_tmul]
  rfl

variable {I : Type} [Fintype I]

theorem columns (u : I → R f x p L) (v : I → R g y p L) (a : Orbit f x) (b : Orbit g y) :
    value f x g y p L a b (external f x g y p L (∑ i, u i ⊗ₜ[ZMod p] v i)) =
    ∑ i, eval g y p L b (v i) * eval f x p L a (u i) := by
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => (product_value f x g y p L _ _ a b).trans (mul_comm _ _)

theorem decompose (u : Module.Basis I (ZMod p) (R f x p L))
    (t : R f x p L ⊗[ZMod p] R g y p L) :
    ∃ v : I → R g y p L, t = ∑ i, u i ⊗ₜ[ZMod p] v i := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    refine ⟨fun i => (u.repr a i) • b,?_⟩
    simp only [← TensorProduct.smul_tmul,← TensorProduct.sum_tmul,u.sum_repr]
  | add t s h k =>
    obtain ⟨v,rfl⟩ := h
    obtain ⟨w,rfl⟩ := k
    exact ⟨fun i => v i + w i,by simp only [TensorProduct.tmul_add,Finset.sum_add_distrib]⟩

end MinimalSystems.Products
