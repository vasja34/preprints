module

public import UnaryHeights.Construction.Operators

@[expose] public section

-- Ordinary categorical part of the marked realization. In the geometric
-- application C is the homotopy category, not an assumed model of SH in Lean.
noncomputable section
namespace GaussianModel.Marked
open CategoryTheory CategoryTheory.Limits ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem

universe u v
variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] (E : C)
variable {X Y Z : Type}

abbrev object (I : Type) := ∐ (fun _ : I => E)
def label (x : X) : E ⟶ object E X := Limits.Sigma.ι (fun _ : X => E) x
def send (f : X → Y) : object E X ⟶ object E Y :=
  Limits.Sigma.desc (fun x => label E (f x))

@[simp] theorem on_label (f : X → Y) (x : X) :
    label E x ≫ send E f = label E (f x) :=
  Limits.Sigma.ι_comp_desc _ _

theorem unique (f : X → Y) (m : object E X ⟶ object E Y)
    (h : ∀ x, label E x ≫ m = label E (f x)) : m = send E f :=
  Limits.Sigma.hom_ext _ _ (fun x => (h x).trans (on_label E f x).symm)

theorem comp (f : X → Y) (g : Y → Z) :
    send E f ≫ send E g = send E (g ∘ f) := by
  apply unique
  intro x
  rw [← Category.assoc,on_label,on_label]
  rfl

theorem identity : send E (id : X → X) = 𝟙 (object E X) :=
  (unique E _ _ (fun _ => Category.comp_id _)).symm

def automorphism (f : X ≃ X) : object E X ≅ object E X where
  hom := send E f
  inv := send E f.symm
  hom_inv_id := by rw [comp,show f.symm ∘ f = id from funext f.symm_apply_apply,identity]
  inv_hom_id := by rw [comp,show f ∘ f.symm = id from funext f.apply_symm_apply,identity]

theorem faithful [HasZeroMorphisms C] (nz : ¬IsZero E) : Function.Injective (send E (X := X) (Y := Y)) := by
  classical
  intro f g e
  funext x
  by_contra h
  let d : Y → (E ⟶ E) := fun y => if y = f x then 𝟙 E else 0
  let proj : object E Y ⟶ E := Limits.Sigma.desc (f := fun _ : Y => E) d
  have eval (y : Y) : label E y ≫ proj = d y := Limits.Sigma.ι_comp_desc d y
  have eq := congrArg (fun m : object E X ⟶ object E Y => (label E x ≫ m) ≫ proj) e
  change (label E x ≫ send E f) ≫ proj = (label E x ≫ send E g) ≫ proj at eq
  rw [on_label,on_label,eval,eval] at eq
  exact nz ((IsZero.iff_id_eq_zero E).mpr (by simpa [d,Ne.symm h] using eq))

variable (p : Nat.Primes) (ι : Type) [Fintype ι]
def Frob := automorphism E (latticeFrob p ι).toEquiv

theorem reduction :
    send E (fun S : omega.M.Sub ι => omega.red p S) ≫ (Frob E p ι).hom =
      send E (fun S : omega.M.Sub ι => omega.red p S) := by
  change send E _ ≫ send E (phi p ι) = _
  rw [comp]
  exact congrArg (send E) (funext fun S => phi_red S)

variable {p ι} {κ : Type} [Fintype κ]
theorem matrix (t : Matrix κ ι (AlgebraicClosureZMod p)) :
    send E (fun U : Spaces p ι => U.map t) ≫ (Frob E p κ).hom =
    (Frob E p ι).hom ≫ send E (fun V : Spaces p ι => V.map (t.map fun x => x ^ p.val)) := by
  change send E _ ≫ send E (phi p κ) = send E (phi p ι) ≫ send E _
  rw [comp,comp]
  exact congrArg (send E) (funext fun U => phi_map t U)

theorem separates [HasZeroMorphisms C] (nz : ¬IsZero E) (p : Nat.Primes) :
    send E (pairIso p Unit (Equiv.refl Bool)) ≠ send E (pairIso p Unit (Equiv.swap true false)) := by
  intro eq
  obtain ⟨U,h⟩ := RankConstruction.moved (M p) (omega.res p).mass
  have e := congrFun (faithful E nz eq) U
  apply h
  apply RankConstruction.comp_ext
  intro b
  have a := congrArg ((RankConstruction.proj (M p) b).app Unit) e
  rw [proj_pair,proj_pair] at a
  have z := (bijective p Unit).1 a
  rw [RankConstruction.swap,RankConstruction.pair_proj,Hom.app_eq_a]
  cases b <;> exact z.symm

end GaussianModel.Marked
