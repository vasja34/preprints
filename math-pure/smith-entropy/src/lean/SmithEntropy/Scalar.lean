module

public import SmithEntropy.Flags
public import SmithEntropy.Index

@[expose] public section
noncomputable section

/-! Scalar saturation. A dependent column is discarded before forming the raw lattice. -/

namespace SmithEntropy.Flag

open Module Submodule Function
variable {R : Type} [DecidableEq R] {n : ℕ}
variable (u : R → Prop) (v : Matrix R (Fin n) ℤ)
open scoped Classical

def sat (k : ℕ) : AddSubgroup (R → ℤ) :=
  (space u v k).toAddSubgroup.comap (rat R).toAddMonoidHom

def raw (k : ℕ) : AddSubgroup (R → ℤ) :=
  (span ℤ (vector v '' chosen u v k)).toAddSubgroup

def axisMap (i : Fin n) : ℤ →+ (R → ℤ) where
  toFun a := a • vector v (.inr i)
  map_zero' := zero_smul _ _
  map_add' _ _ := add_smul _ _ _

def den (i : Fin n) := sat u v i.val ⊔ (axisMap v i).range
def step (i : Fin n) := (den u v i).relIndex (sat u v (i.val+1))

theorem mem_sat {x : R → ℤ} {k : ℕ} : x ∈ sat u v k ↔ rat R x ∈ space u v k := Iff.rfl

theorem raw_le {k : ℕ} (hk : k ≤ n) : raw u v k ≤ sat u v k := by
  intro x hx
  change x ∈ span ℤ _ at hx
  apply (mem_sat ..).mpr
  induction hx using span_induction with
  | mem x h =>
    obtain ⟨a,h,rfl⟩ := h
    rw [← same_span u v hk]
    exact subset_span ⟨a,h,rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a x _ hx => rw [map_smul]; exact (space u v k).toAddSubgroup.zsmul_mem hx a

theorem step_le (i : Fin n) : den u v i ≤ sat u v (i.val+1) := by
  apply sup_le
  · intro x hx
    rw [mem_sat, space_step]
    exact Submodule.mem_sup_right (show rat R x ∈ space u v i.val from hx)
  · rintro _ ⟨a,rfl⟩
    rw [mem_sat, space_step]
    change rat R (a • vector v (.inr i)) ∈ _
    rw [map_smul]
    exact Submodule.mem_sup_left (show a • col v (.inr i) ∈ ℚ ∙ col v (.inr i) from
      (ℚ ∙ col v (.inr i)).toAddSubgroup.zsmul_mem (Submodule.mem_span_singleton_self _) a)

theorem active_kernel {i : Fin n} (h : active u v i) {a : ℤ}
    (ha : axisMap v i a ∈ sat u v i.val) : a = 0 := by
  by_contra ne
  apply h
  rw [mem_sat] at ha
  change rat R (a • vector v (.inr i)) ∈ _ at ha
  rw [map_smul,← Int.cast_smul_eq_zsmul ℚ] at ha
  exact ((space u v i.val).smul_mem_iff (Int.cast_ne_zero.mpr ne)).mp ha

theorem passive {i : Fin n} (h : ¬ active u v i) :
    (axisMap v i).range ≤ sat u v i.val := by
  rintro _ ⟨a,rfl⟩
  exact (sat u v i.val).zsmul_mem
    (show vector v (.inr i) ∈ sat u v i.val from not_not.mp h) a

theorem raw_pivot {i : Fin n} (h : active u v i) :
    raw u v (i.val+1) = raw u v i.val ⊔ (axisMap v i).range := by
  rw [raw,chosen_step,ite_eq_left h,Set.image_insert_eq,span_insert,sup_comm]
  ext x
  rw [mem_toAddSubgroup,Submodule.mem_sup,AddSubgroup.mem_sup]
  simp only [raw,mem_toAddSubgroup,mem_span_singleton, AddMonoidHom.mem_range]
  rfl

theorem scalar_update (i : Fin n) :
    (raw u v (i.val+1)).relIndex (sat u v (i.val+1)) =
    (raw u v i.val).relIndex (sat u v i.val) * step u v i := by
  by_cases h : active u v i
  · rw [raw_pivot u v h,step,← AddSubgroup.relIndex_mul_relIndex _ (den u v i) _
      (sup_le_sup (raw_le u v i.isLt.le) le_rfl) (step_le u v i)]
    congr 1
    apply Index.enlarge (raw_le u v i.isLt.le)
    rintro _ ⟨hx,⟨a,rfl⟩⟩
    rw [active_kernel u v h hx,map_zero]
    exact zero_mem _
  · have a : raw u v (i.val+1) = raw u v i.val := by
      rw [raw,chosen_step,ite_eq_right h]; rfl
    have b : den u v i = sat u v i.val := sup_eq_left.mpr (passive u v h)
    rw [a,step,b, AddSubgroup.relIndex_mul_relIndex _ _ _ (raw_le u v i.isLt.le)
      (b ▸ step_le u v i : sat u v i.val ≤ sat u v (i.val+1))]

variable [Fintype R]

theorem initial {x : R → ℤ} :
    x ∈ sat u v 0 ↔ ∀ j, ¬u j → x j = 0 := by
  have e : col v '' prior u 0 = (Pi.basisFun ℚ R) '' {j | u j} := by
    ext y
    constructor
    · rintro ⟨j|i,h,rfl⟩
      · exact ⟨j,h,by rw [Pi.basisFun_apply,axis]⟩
      · simp [prior] at h
    · rintro ⟨j,h,rfl⟩
      exact ⟨.inl j,h,by rw [Pi.basisFun_apply,axis]⟩
  rw [mem_sat,space,e,Basis.mem_span_image]
  simp only [Set.subset_def,Finset.mem_coe,Finsupp.mem_support_iff,Pi.basisFun_repr,
    Set.mem_ofPred_eq]
  simp [rat,not_imp_comm]

theorem at_zero : raw u v 0 = sat u v 0 := by
  apply le_antisymm (raw_le u v (Nat.zero_le _))
  intro x hx
  have e : vector v '' chosen u v 0 = (Pi.basisFun ℤ R) '' {j | u j} := by
    ext y
    constructor
    · rintro ⟨j|i,h,rfl⟩
      · exact ⟨j,h,by rw [Pi.basisFun_apply]; rfl⟩
      · simp [chosen] at h
    · rintro ⟨j,h,rfl⟩
      exact ⟨.inl j,h,by rw [Pi.basisFun_apply]; rfl⟩
  rw [raw,e,mem_toAddSubgroup,Basis.mem_span_image]
  intro j hj
  contrapose hj
  simp [(initial u v).mp hx j hj]

omit [Fintype R] in
theorem at_end (h : complete u v) : sat u v n = ⊤ := by
  ext; rw [mem_sat,h];simp

theorem step_product (h : complete u v) :
    ∏ i, step u v i = (raw u v n).index := by
  let t (k : ℕ) := (raw u v k).relIndex (sat u v k)
  let d (k : ℕ) := if hk : k < n then step u v ⟨k,hk⟩ else 1
  have p : (∏ i, step u v i) = ∏ i : Fin n, d i.val := by simp [d]
  rw [p,Fin.prod_univ_eq_prod_range,
    Finset.prod_range_induction d t (by simp [t,at_zero]) n
      (fun k hk => by simpa [t,d,hk] using scalar_update u v ⟨k,hk⟩)]
  simp [t,at_end u v h]

end SmithEntropy.Flag
