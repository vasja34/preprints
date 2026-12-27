module

public import LocalHilbert.Blocks
public import LocalHilbert.Counting

/-! One change of the finite outcome labels for two binary graph observations.
The function defining an observation does not depend on its partner. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open SymplecticTomography SymplecticTomography.MarkedPaths
open scoped NNReal ENNReal Classical
variable (A : ArithmeticGaussianGeometry)
open Finset
variable {k : ℕ} {I : Block}

def question (B : Mat k) (w : Vec k × Vec k) := w.1 + B w.2

@[instance_reducible] def ask (e : Word I ≃ Vec k × Vec k) (B : Mat k) : Event :=
  Setoid.ker (fun w => question B (e (read I w)))

theorem ask_on (e : Word I ≃ Vec k × Vec k) (B : Mat k) :
    (ask e B).IsSupportedOn I := fun _ _ he => congrArg (fun w => question B (e w)) he

theorem label_card (h : Binary I) (n : I.card = 2*k) :
    Fintype.card (Word I) = Fintype.card (Vec k × Vec k) := by
  rw [word_card h,n,two_mul,pow_add,Fintype.card_prod,vec_card]

theorem combine {U W : Submodule Bit (Vec k)} (d : IsCompl U W)
    {c c' : U} {p p' : W} :
    (c.val + p.val = c'.val + p'.val) ↔ c = c' ∧ p = p' := by
  have e := (U.prodEquivOfIsCompl W d).injective.eq_iff (a:=(c,p)) (b:=(c',p'))
  rw [Prod.mk.injEq] at e
  exact e

/-- The extra kernel coordinate retains all information erased by both questions. -/
theorem coordinates (h : Binary I) (n : I.card = 2*k) (B D : Mat k) :
    ∃ (d : Parts I (Module.finrank Bit (LinearMap.ker (B-D))) (rank (B-D)))
      (e : Word I ≃ Vec k × Vec k),
      ask e B = coordinatePartition (d.C ∪ d.P) ∧
      ask e D = coordinatePartition (d.C ∪ d.Q) := by
  let M := B-D
  obtain ⟨d⟩ := parts_exist (I:=I) (c:=Module.finrank Bit (LinearMap.ker M))
    (r:=rank M) (by rw [n,add_comm,dimensions])
  let U := LinearMap.range M
  let Z := LinearMap.ker M
  obtain ⟨W,hw⟩ := Submodule.exists_isCompl U
  have hw' : d.C.card = Module.finrank Bit W := by
    have e := Submodule.finrank_add_eq_of_isCompl hw
    rw [show Module.finrank Bit (Vec k) = k by simp [Vec]] at e
    rw [d.cdim]
    exact Nat.add_left_cancel ((dimensions M).trans e.symm)
  let co := encode d.C W (binary_sub h d.inC) hw'
  let po := encode d.P U (binary_sub h d.inP) d.pdim
  let qo := encode d.Q U (binary_sub h d.inQ) d.qdim
  let zo := encode d.Z Z (binary_sub h d.inZ) d.zdim
  let c (w : Word I) := co (readPart d.inC w)
  let p (w : Word I) := po (readPart d.inP w)
  let q (w : Word I) := qo (readPart d.inQ w)
  let z (w : Word I) := zo (readPart d.inZ w)
  choose l hl using (fun u : U => u.property)
  let y (w : Word I) := l (p w - q w) + (z w).val
  have hy (w : Word I) : M (y w) = (p w).val - (q w).val := by
    have hz : M (z w).val = 0 := (z w).property
    rw [show y w = _ + _ from rfl,map_add,hz,add_zero,hl]
    rfl
  let pair (w : Word I) := ((c w).val + (p w).val - B (y w), y w)
  have first (w) : question B (pair w) = (c w).val + (p w).val := sub_add_cancel _ _
  have second (w) : question D (pair w) = (c w).val + (q w).val := by
    have he : B (y w) - D (y w) = (p w).val - (q w).val := hy w
    change (c w).val + (p w).val - B (y w) + D (y w) = _
    rw [show B (y w) = _ from (sub_eq_iff_eq_add.mp he)]
    abel
  have hinj : Function.Injective pair := by
    intro a b he
    have h₁ := congrArg (question B) he
    have h₂ := congrArg (question D) he
    rw [first,first,combine hw.symm] at h₁
    rw [second,second,combine hw.symm] at h₂
    have h₃ : y a = y b := congrArg Prod.snd he
    unfold y at h₃
    rw [h₁.2,h₂.2] at h₃
    exact part_ext d (co.injective h₁.1) (po.injective h₁.2) (qo.injective h₂.2)
      (zo.injective (Subtype.ext (add_left_cancel h₃)))
  let e := Equiv.ofBijective pair ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj,label_card h n⟩)
  refine ⟨d,e,Setoid.ext fun x y' => ?_,Setoid.ext fun x y' => ?_⟩
  · rw [coor_union]
    change question B (pair (read I x)) = question B (pair (read I y')) ↔
      read d.C x = read d.C y' ∧ read d.P x = read d.P y'
    rw [first,first,combine hw.symm,show c _ = c _ ↔ _ from co.injective.eq_iff,
      show p _ = p _ ↔ _ from po.injective.eq_iff]
    rfl
  · rw [coor_union]
    change question D (pair (read I x)) = question D (pair (read I y')) ↔
      read d.C x = read d.C y' ∧ read d.Q x = read d.Q y'
    rw [second,second,combine hw.symm,show c _ = c _ ↔ _ from co.injective.eq_iff,
      show q _ = q _ ↔ _ from qo.injective.eq_iff]
    rfl

end LocalHilbert
