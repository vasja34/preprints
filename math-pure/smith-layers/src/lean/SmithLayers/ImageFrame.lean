module

public import SmithLayers.DvrLoop
public import SmithLayers.Retraction

@[expose] public section

noncomputable section
namespace SmithLayers.Local

open ArithmeticProofFramework SmithLayers.Integral SmithLayers.Measure
variable {I J B C : Type} [Fintype I] [Fintype J] [Fintype B] [Fintype C]
  (R : Type) [CommRing R]

theorem id_minus [DecidableEq J] (A : Matrix J I ℤ) (B : Matrix I J ℤ)
    (x : J → R) : linear R (1 - A * B) x = x - linear R A (linear R B x) := by
  rw [mv,cast_minus,cast_id,Matrix.sub_mulVec,Matrix.one_mulVec,cast_product,mv,mv,
    Matrix.mulVec_mulVec]

variable [DecidableEq I]

theorem split_span [DecidableEq J] {A : Matrix J I ℤ} {B : Matrix I J ℤ}
    (s : B * A = 1) : span R A = null R (1-A*B) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [null, LinearMap.mem_ker,id_minus,mv R B,mv R A,Matrix.mulVec_mulVec,
      ← cast_product R B A,s,cast_id,Matrix.one_mulVec,mv,sub_self]
  intro x k
  rw [null,LinearMap.mem_ker,id_minus,sub_eq_zero] at k
  exact ⟨_,k.symm⟩

theorem split_sp [IsDomain R] [CharZero R] {A : Matrix J I ℤ} (s : Retracts A) :
    sp R (span ℚ A) = span R A := by
  classical
  obtain ⟨L,a⟩ := s
  rw [split_span ℚ a,equations_commute,split_span R a]

variable [DecidableEq B] {M : Matrix J I ℤ} {q : B → ℤ}

def select (q : B → ℤ) := Matrix.diagonal (fun i : Active q => q i.val)
def positions (q : B → ℤ) := (Matrix.diagonal q).submatrix (fun i : Active q => i.val) id

def activePart (Y : Matrix J B ℤ) (q : B → ℤ) := Y.submatrix id (fun i : Active q => i.val)

omit [DecidableEq I] [Fintype J] in
theorem reassemble (Y : Matrix J B ℤ) (q : B → ℤ) :
    Y * Matrix.diagonal q = activePart Y q * positions q := by
  ext j b
  rw [Matrix.mul_apply,← Fintype.sum_subtype_add_sum_subtype (fun i => q i ≠ 0)]
  have z (i : {i // ¬q i ≠ 0}) : Matrix.diagonal q i.val b = 0 := by
    have k := not_not.mp i.property
    rw [Matrix.diagonal_apply]
    split <;> trivial
  simp only [z,mul_zero,Finset.sum_const_zero,add_zero]
  rfl

omit [DecidableEq I] in
theorem pos_apply (q : B → ℤ) (x : B → R) (i : Active q) :
    linear R (positions q) x i = (q i.val : R) * x i.val := by
  change (intMatrixCast R (Matrix.diagonal q)).mulVec x i.val = _
  rw [cast_diag,Matrix.mulVec_diagonal]

omit [DecidableEq I] in
theorem span_pos (q : B → ℤ) : span R (positions q) = span R (select q) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨fun i => x i.val,?_⟩
    funext i
    rw [pos_apply,mv,select,cast_diag,Matrix.mulVec_diagonal]
  rintro ⟨x,rfl⟩
  refine ⟨fun i => if h : q i ≠ 0 then x ⟨i,h⟩ else 0,?_⟩
  funext i
  rw [pos_apply,dite_eq_left i.property,mv,select,cast_diag,Matrix.mulVec_diagonal]

omit [DecidableEq I] in
theorem span_full (q : B → ℤ) : span ℚ (select q) = ⊤ := by
  apply top_unique
  intro x _
  refine ⟨fun i => x i / (q i.val : ℚ),?_⟩
  funext i
  rw [mv,select,cast_diag,Matrix.mulVec_diagonal,mul_div_cancel₀ _ (Int.cast_ne_zero.mpr i.property)]

omit [Fintype J] [DecidableEq B] in
theorem same_span (M : Matrix J I ℤ) (V : Matrix I B ℤ) (W : Matrix B I ℤ)
    (e : V * W = 1) : span R (M*V) = span R M := by
  rw [span,product,LinearMap.range_comp]
  have s : LinearMap.range (linear R V) = ⊤ := by
    apply top_unique
    intro x _
    refine ⟨linear R W x,?_⟩
    rw [mv,mv,Matrix.mulVec_mulVec,← cast_product,e,cast_id,Matrix.one_mulVec]
  rw [s,Submodule.map_top]
  rfl

theorem active_frame (s : Smith M q) :
    ∃ U : Matrix J (Active q) ℤ, Retracts U ∧ span ℚ M = span ℚ U ∧
    ∀ (S : Type) [CommRing S], span S M = (span S (select q)).map (linear S U) := by
  obtain ⟨V,W,X,Y,v,_,x,y⟩ := s.1.reform
  rw [← y] at x
  have h (S : Type) [CommRing S] :
      span S M = (span S (select q)).map (linear S (activePart Y q)) := by
    rw [← same_span S M V W v, ← y,reassemble,span,product,LinearMap.range_comp,← span,span_pos]
  refine ⟨activePart Y q,⟨_,active_inverse x⟩,?_,h⟩
  rw [h,span_full,Submodule.map_top]
  rfl

variable [IsDomain R] [CharZero R]

theorem local_smith (s : Smith M q) :
    rel (sp R (span ℚ M)) (span R M) = rel (⊤ : Submodule R (Active q → R)) (span R (select q)) := by
  obtain ⟨U,a,t,f⟩ := active_frame s
  rw [t,split_sp R a,span, f R, ← Submodule.map_top,embedding _ _ _ (unit_inj R a)]

open scoped Pointwise
omit [DecidableEq I] in
theorem pull_join {A : Matrix J B ℤ} (e : Retracts A) (Z : Submodule R (B → R))
    (π : R) (n : ℕ) :
    ((Z.map (linear R A)) ⊔ level π n).comap (linear R A) = Z ⊔ level π n := by
  have r : LinearMap.range (linear R A) ⊓ level π n = π^n • LinearMap.range (linear R A) := by
    change span R A ⊓ level π n = π^n • span R A
    rw [← split_sp R e]
    by_cases c : π = 0
    · subst π; cases n <;> simp [level]
    exact sp_pure R _ c n
  have u : (level π n).map (linear R A) = LinearMap.range (linear R A) ⊓ level π n := by
    rw [r,level,Submodule.map_pointwise_smul,Submodule.map_top]
  have m : Z.map (linear R A) ≤ LinearMap.range (linear R A) := by
    rw [← Submodule.map_top]; exact Submodule.map_mono le_top
  apply Submodule.map_injective_of_injective (unit_inj R e)
  rw [Submodule.map_comap_eq,Submodule.map_sup,u,sup_comm _ (level π n),
    ← inf_sup_assoc_of_le _ m,sup_comm]

theorem local_truncated (s : Smith M q) (π : R) (n : ℕ) :
    rel (sp R (span ℚ M)) (span R M ⊔ level π n) =
      rel (⊤ : Submodule R (Active q → R)) (span R (select q) ⊔ level π n) := by
  obtain ⟨U,a,t,f⟩ := active_frame s
  rw [t,split_sp R a,span,f R,← Submodule.map_top,image,pull_join R a]


end SmithLayers.Local
