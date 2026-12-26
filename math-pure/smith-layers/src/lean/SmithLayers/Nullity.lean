module

public import SmithLayers.Transpose
public import SmithLayers.PinProfile

@[expose] public section

noncomputable section
namespace SmithLayers.Pins

open SmithLayers.Integral Finset
variable {I E D : Type} [Fintype I] [Fintype E] [Fintype D] {q : D → ℤ}
  {L : Matrix E I ℤ}

abbrev ZeroPos (q : D → ℤ) := {i : D // ¬ q i ≠ 0}
def free (q : D → ℤ) := Fintype.card D - Fintype.card (Active q)

theorem free_count (q : D → ℤ) : Fintype.card (ZeroPos q) = free q :=
  Fintype.card_subtype_compl (fun i => q i ≠ 0)

omit [Fintype E] [Fintype D] in
theorem kernel_free (h : Rectangular L q) :
    Nonempty (↥L.mulVecLin.ker ≃+ (ZeroPos q → ℤ)) := by
  obtain ⟨v,s,u,h⟩ := h
  let f : ↥L.mulVecLin.ker →+ (ZeroPos q → ℤ) :=
    AddMonoidHom.mk' (fun x i => (v.symm x.val) i.val)
      (fun x y => funext fun i => congrFun (map_add v.symm x.val y.val) i.val)
  have z (x : ↥L.mulVecLin.ker) (i) (m : q i ≠ 0) : v.symm x.val i = 0 := by
    have t := h (v.symm x.val)
    rw [v.apply_symm_apply,show L.mulVec x.val = 0 from x.property,map_zero] at t
    exact (mul_eq_zero.mp (show q i * v.symm x.val i = 0 from
      congrFun (congrArg Prod.fst t.symm) ⟨i,m⟩)).resolve_left m
  refine ⟨AddEquiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y h
    apply Subtype.ext
    apply v.symm.injective
    funext i
    by_cases m : q i ≠ 0
    · rw [z x i m,z y i m]
    exact congrFun h ⟨i,m⟩
  intro x
  let y : D → ℤ := fun i => if p : q i ≠ 0 then 0 else x ⟨i,p⟩
  have m : v y ∈ L.mulVecLin.ker := by
    apply (LinearMap.mem_ker).mpr
    apply u.injective
    rw [Matrix.mulVecLin_apply,h,map_zero]
    refine Prod.ext (funext fun i => ?_) rfl
    change q i.val * y i.val = 0
    simp [y,i.property]
  refine ⟨⟨v y,m⟩,funext fun i => ?_⟩
  change v.symm (v y) i.val = x i
  rw [v.symm_apply_apply]
  simp [y,i.property]

omit [Fintype E] in
theorem kernel_mod (h : Rectangular L q) (m : ℕ) :
    Nat.card (Mod ↥L.mulVecLin.ker m) = m ^ free q := by
  obtain ⟨e⟩ := kernel_free h
  rw [Nat.card_congr (transportMod e m).toEquiv,mod_free,free_count]

def contribution (q : D → ℤ) (m : ℕ) := ∏ i : Active q, m.gcd (q i.val).natAbs

theorem contributions (q : D → ℤ) (m : ℕ) :
    contribution q m = ∏ i, if q i = 0 then 1 else m.gcd (q i).natAbs := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => q i ≠ 0)]
  have z (i : ZeroPos q) : q i.val = 0 := not_not.mp i.property
  simp only [z, ↓reduceIte,Finset.prod_const_one,mul_one,contribution]
  exact Finset.prod_congr rfl fun i _ => (ite_eq_right i.property).symm

theorem mod_coker (a : Rectangular L q) (m : ℕ) :
    Nat.card (Mod (Coker L) m) =
      contribution q m * m^(Fintype.card E - Fintype.card (Active q)) := by
  obtain ⟨e⟩ := a.cokernel
  exact mod_model (q:=fun i : Active q => (q i.val).natAbs) e
    (fun i => Int.natAbs_ne_zero.mpr i.property) m

theorem active_sum (q : D → ℤ) :
    Fintype.card (Active q) = ∑ i, if q i = 0 then (0:ℕ) else 1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => q i ≠ 0)]
  have z (i : ZeroPos q) : q i.val = 0 := not_not.mp i.property
  simp only [z,↓reduceIte,Finset.sum_const_zero,add_zero]
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using
    (sum_congr (s₁:=univ) (s₂:=univ) rfl fun (i : Active q) _ =>
      (show (1:ℕ) = if q i.val = 0 then 0 else 1 from (ite_eq_right i.property).symm))

theorem turned_count (q : D → ℤ) (s : ℕ) :
    Fintype.card (Active (turned q s)) = Fintype.card (Active q) := by
  rw [active_sum,Fintype.sum_sum_type]
  have v (i : Active q) : turned q s (.inl i) ≠ 0 := i.property
  simp [v,show ∀ i, turned q s (.inr i) = 0 from fun _ => rfl]

theorem turned_product (q : D → ℤ) (s m : ℕ) : contribution (turned q s) m = contribution q m := by
  rw [contributions,Fintype.prod_sum_type]
  have v (i : Active q) : turned q s (.inl i) ≠ 0 := i.property
  simp [v,show ∀ i, turned q s (.inr i) = 0 from fun _ => rfl]
  rfl

theorem mod_transpose [DecidableEq D] [DecidableEq I] [DecidableEq E]
    (a : Rectangular L q) (m : ℕ) :
    Nat.card (Mod (Coker L.transpose) m) = contribution q m * m^free q := by
  obtain ⟨s,h⟩ := a.transpose
  rw [mod_coker h,turned_count,turned_product,free,a.shape.1]

theorem pad_product (P U : Type) [Fintype P] [Fintype U] (q : D → ℤ) (m : ℕ) :
    contribution (padded P U q) m = contribution q m := by
  rw [contributions,contributions]
  simp [padded,Fintype.prod_sum_type]
  rfl

theorem pad_active (P U : Type) [Fintype P] [Fintype U] (q : D → ℤ) :
    Fintype.card (Active (padded P U q)) = Fintype.card P + Fintype.card (Active q) := by
  rw [active_sum,active_sum]
  simp [padded,Fintype.sum_sum_type]
  rfl

theorem pad_free (P U : Type) [Fintype P] [Fintype U] (q : D → ℤ) :
    free (padded P U q) = Fintype.card U + free q := by
  have := Fintype.card_subtype_le (fun i => q i ≠ 0)
  unfold free Active
  rw [show Fintype.card {i // padded P U q i ≠ 0} = _ from pad_active P U q]
  simp only [Fintype.card_sum,Active]
  omega

end SmithLayers.Pins
