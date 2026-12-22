module

public import UnaryHeights.Comparison.Cycle

@[expose] public section

noncomputable section
namespace RankComparison.Cycle
open Function
variable {X : Type} (f : X → X) (x : X) (p : ℕ) [Fact p.Prime]
  (L : Type) [Field L] [Algebra (ZMod p) L] [CharP L p]

-- The definition uses the orbit and the arithmetic Frobenius alone.
def functions : Subalgebra (ZMod p) (Orbit f x → L) where
  carrier := {u | ∀ y, u (next f x y) = (u y)^p}
  mul_mem' := by
    intro a b ha hb y
    rw [Pi.mul_apply,Pi.mul_apply,ha y,hb y,mul_pow]
  add_mem' := by
    intro a b ha hb y
    rw [Pi.add_apply,Pi.add_apply,ha y,hb y,add_pow_char]
  algebraMap_mem' := by
    intro a y
    change algebraMap (ZMod p) L a = (algebraMap (ZMod p) L a)^p
    rw [← map_pow,ZMod.pow_card]

abbrev R := ↥(functions f x p L)

def eval (y : Orbit f x) : R f x p L →ₐ[ZMod p] L :=
  (Pi.evalAlgHom (ZMod p) (fun _ : Orbit f x => L) y).comp (functions f x p L).val

theorem eval_step (y : Orbit f x) (u : R f x p L) :
    eval f x p L (next f x y) u = (eval f x p L y u)^p := u.property y

theorem iterate (n : ℕ) (u : R f x p L) :
    eval f x p L (atDay f x n) u = (eval f x p L (atDay f x 0) u)^(p^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [← next_day,eval_step,ih,pow_succ,pow_mul]

theorem determined (u v : R f x p L)
    (h : eval f x p L (atDay f x 0) u = eval f x p L (atDay f x 0) v) : u = v := by
  apply Subtype.ext
  funext y
  obtain ⟨n,rfl⟩ := visits f x y
  change eval f x p L (atDay f x n) u = eval f x p L (atDay f x n) v
  rw [iterate f x p L n u,iterate f x p L n v,h]

variable [IsAlgClosed L] (d : 0 < period f x)

def rep (d : 0 < period f x) : FieldAt f x p →ₐ[ZMod p] R f x p L :=
  (AlgHom.pi (chart f x p L d)).codRestrict (functions f x p L) fun a y => step f x d p L y a

theorem rep_eval (y : Orbit f x) (a : FieldAt f x p) :
    eval f x p L y (rep f x p L d a) = chart f x p L d y a := rfl

theorem onto : Surjective (rep f x p L d) := by
  intro u
  let j := atDay f x 0
  let K := FieldAt f x p
  let _ : Fintype K := Fintype.ofFinite K
  have c : Fintype.card K = p ^ period f x :=
    (Nat.card_eq_fintype_card (α := K)).symm.trans (GaloisField.card p _ d.ne')
  have eq : (eval f x p L j u)^(Fintype.card K) = eval f x p L j u := by
    have e : atDay f x (period f x) = j := Subtype.ext (isPeriodicPt_minimalPeriod f x)
    rw [c,← iterate,e]
  obtain ⟨a,ha⟩ := in_range p L (chart f x p L d j) _ eq
  exact ⟨a,determined f x p L _ _ ha⟩

def model (d : 0 < period f x) : FieldAt f x p ≃ₐ[ZMod p] R f x p L :=
  AlgEquiv.ofBijective (rep f x p L d) ⟨(rep f x p L d).injective,onto f x p L d⟩

include d in
theorem finite_etale : Module.Finite (ZMod p) (R f x p L) ∧
    Algebra.Etale (ZMod p) (R f x p L) ∧
    Module.finrank (ZMod p) (R f x p L) = period f x := by
  let a := model f x p L d
  let _ := etale f x p
  exact ⟨Module.Finite.of_surjective a.toLinearMap a.surjective,Algebra.Etale.of_equiv a,
    a.toLinearEquiv.finrank_eq.symm.trans (GaloisField.finrank p d.ne')⟩

include d in
theorem points : Bijective (eval f x p L) := by
  constructor
  · intro y z h
    apply (chart f x p L d).injective
    ext a
    rw [← rep_eval,← rep_eval,h]
  · intro u
    let a := model f x p L d
    obtain ⟨y,hy⟩ := (chart f x p L d).surjective (u.comp a.toAlgHom)
    refine ⟨y,?_⟩
    ext b
    obtain ⟨z,rfl⟩ := a.surjective b
    exact DFunLike.congr_fun hy z

end RankComparison.Cycle
