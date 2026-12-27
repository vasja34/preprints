module

public import SmithEntropy.Profile
public import SmithEntropy.Gluing
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section
noncomputable section

/-! An intrinsic query uses the growth of a multiplication kernel. It is independent of the chosen presentation by cyclic groups. -/

namespace SmithEntropy.Layers


open Function Finset
variable {I G H : Type} [AddCommGroup G] [AddCommGroup H]

def killed (G : Type) [AddCommGroup G] (m : ℕ) :=
  (nsmulAddMonoidHom m : G →+ G).ker

def lengthAt (G : Type) [AddCommGroup G] (p : Prime) (k : ℕ) :=
  (Nat.card (killed G (p.val ^ k))).factorization p.val

def layer (G : Type) [AddCommGroup G] : Profile := fun q =>
  lengthAt G q.1 (q.2+1) - lengthAt G q.1 q.2

theorem intrinsic (e : G ≃+ H) (m : ℕ) :
    Nat.card (killed G m) = Nat.card (killed H m) := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e.toEquiv
  intro x
  change m • x = 0 ↔ m • e x = 0
  rw [← map_nsmul,e.map_eq_zero_iff]

theorem invariant (e : G ≃+ H) : layer G = layer H := by
  ext1 q; simp only [layer,lengthAt,intrinsic e]

abbrev GroupOf (d : I → ℕ) := (i : I) → ZMod (d i)

variable [Fintype I] (d : I → ℕ)

theorem size_of_group : Nat.card (GroupOf d) = ∏ i, d i := by
  rw [GroupOf,Nat.card_pi];simp [Nat.card_zmod]

theorem split_kernel (m : ℕ) [∀ i, NeZero (d i)] :
    Nat.card (killed (GroupOf d) m) = ∏ i, (d i).gcd m := by
  let e : killed (GroupOf d) m ≃ (∀ i, killed (ZMod (d i)) m) := {
    toFun := fun x i => ⟨x.val i, congrFun (show m • x.val = 0 from x.property) i⟩
    invFun := fun x => ⟨fun i => (x i).val,funext fun i => (x i).property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_pi]
  apply prod_congr rfl
  intro i _
  rw [killed,IsAddCyclic.card_nsmulAddMonoidHom_ker,Nat.card_zmod]

theorem depth (p : Prime) (k : ℕ) [∀ i, NeZero (d i)] :
    lengthAt (GroupOf d) p k = ∑ i, min ((d i).factorization p.val) k := by
  rw [lengthAt,split_kernel,Nat.factorization_prod (fun i _ =>
    (Nat.gcd_pos_of_pos_left _ (NeZero.pos _)).ne'),_root_.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [Nat.factorization_gcd (NeZero.ne _) (pow_ne_zero _ p.property.ne_zero),
    Finsupp.inf_apply,p.property.factorization_pow,Finsupp.single_eq_same]

def levels : Profile := fun q => ∑ i, if q.2 < (d i).factorization q.1.val then 1 else 0

theorem read_levels [∀ i, NeZero (d i)] : layer (GroupOf d) = levels d := by
  ext1 ⟨p,k⟩
  change lengthAt _ p (k+1) - lengthAt _ p k = ∑ i, if k < (d i).factorization p.val then 1 else 0
  rw [depth,depth]
  apply Nat.sub_eq_of_eq_add
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> omega

theorem presentation [Finite G] (f : (I → ℤ) →+ G) (hf : Surjective f) :
    ∃ d : I → ℕ, (∀ i, 0 < d i) ∧ Nonempty (G ≃+ GroupOf d) := by
  let l := f.toIntLinearMap
  let e := l.quotKerEquivOfSurjective hf
  have t := (Submodule.finiteQuotient_iff l.ker).mp (Finite.of_equiv G e.symm.toEquiv)
  let b := Pi.basisFun ℤ I
  exact ⟨fun i => (Submodule.smithNormalFormCoeffs b t i).natAbs,
    fun i => Int.natAbs_pos.mpr (Submodule.smithNormalFormCoeffs_ne_zero _ _ _),
    ⟨e.symm.toAddEquiv.trans (l.ker.quotientEquivPiZMod b t)⟩⟩

end SmithEntropy.Layers
