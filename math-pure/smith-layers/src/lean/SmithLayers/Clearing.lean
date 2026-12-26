module

public import SmithLayers.Primitive

@[expose] public section

noncomputable section
namespace SmithLayers.Tensor
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Integral SmithLayers.Measure SmithLayers.Weighted Finset
open scoped ENNReal

variable {A B D E F : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype E]
  [Fintype F] [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq E]
  [DecidableEq F] {J : Matrix E A ℤ} {π : Matrix F E ℤ} {K : Matrix E B ℤ}

theorem reindex_cols (M : Matrix E B ℤ) (e : D ≃ B) :
    Reform M (M.submatrix id e) := by
  classical
  let p : Matrix B D ℤ := (1 : Matrix B B ℤ).submatrix id e
  let q : Matrix D B ℤ := (1 : Matrix B B ℤ).submatrix e id
  have u : M * p = M.submatrix id e := by
    unfold p
    rw [← Matrix.submatrix_id_id M,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
      Matrix.mul_one, Matrix.submatrix_id_id]
  refine ⟨p,q,1,1,?_,?_,by rw [Matrix.one_mul,u],by rw [Matrix.one_mul,u]⟩
  · rw [show p * q = _ from Matrix.submatrix_mul_equiv (1 : Matrix B B ℤ) 1 id e id,
      Matrix.one_mul,Matrix.submatrix_id_id]
  · unfold p q
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,Matrix.one_mul]
    ext i j
    simp [Matrix.one_apply]

omit [DecidableEq F] in
theorem delete_first (j : QuotientRows J π) (K : Matrix E B ℤ) :
    Reform (Matrix.fromCols J K) (Matrix.fromBlocks 1 0 0 (π * K) : Matrix (A ⊕ F) (A ⊕ B) ℤ) := by
  obtain ⟨L,U,a,b,c⟩ := j
  refine ⟨Matrix.fromBlocks 1 (-(L*K)) 0 1, Matrix.fromBlocks 1 (L*K) 0 1,
    Matrix.fromRows L π, Matrix.fromCols J U,?_,?_,?_,?_⟩
  · simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  · simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  · rw [← Matrix.mul_assoc,Matrix.fromRows_mul_fromCols,Matrix.fromBlocks_multiply,a,b]
    simp
  · rw [Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromBlocks]
    have e := congrArg (· * K) c
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_assoc] at e
    simp only [Matrix.mul_one,Matrix.mul_zero,add_zero,zero_add,Matrix.mul_neg]
    rw [← sub_eq_neg_add, ← eq_sub_iff_add_eq.mpr ((add_comm _ _).trans e)]

theorem eliminate (j : QuotientRows J π) (K : Matrix E B ℤ) :
    Reform (Matrix.fromCols J K) (pad A Empty (π * K)) := by
  let e := Equiv.sumCongr (Equiv.refl A) (Equiv.emptySum Empty B)
  let M : Matrix (A ⊕ F) (A ⊕ B) ℤ := Matrix.fromBlocks 1 0 0 (π*K)
  have p : M.submatrix id e = pad A Empty (π*K) := by
    ext i x
    rcases i with i|i <;> rcases x with x|x|x <;> first | rfl | cases x
  exact p ▸ (delete_first j K).trans (reindex_cols M e)



theorem padded_total {q : D → ℤ} (j : QuotientRows J π) (a : Smith (π*K) q) :
    Smith (Matrix.fromCols J K) (padded A Empty q) :=
  ⟨((eliminate j K).trans ((a.1.reform.pad A Empty).trans
    (pad_diagonal A Empty q))).rectangular, pad_ordered _ _ a.2⟩

def eraseIso (j : QuotientRows J π) (k : Retracts π.transpose) (K : Matrix E B ℤ) :
    Coker (Matrix.fromCols J K) ≃+ Coker (π*K) := by
  let f := (QuotientAddGroup.mk' (columns (π*K))).comp π.mulVecLin.toAddMonoidHom
  refine iso_quot _ f ?_ ?_
  · obtain ⟨T,g⟩ := k
    have t := congrArg Matrix.transpose g
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] at t
    intro x
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (columns (π*K)) x
    refine ⟨T.transpose.mulVec y,?_⟩
    change QuotientAddGroup.mk' _ (π.mulVec (T.transpose.mulVec y)) = _
    rw [Matrix.mulVec_mulVec,t, Matrix.one_mulVec]
  intro x
  obtain ⟨L,U,l,p,r⟩ := j
  change _ ↔ QuotientAddGroup.mk' _ (π.mulVec x) = 0
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨y,h⟩
    change (Matrix.fromCols J K).mulVec y = x at h
    refine ⟨y ∘ Sum.inr,?_⟩
    change (π*K).mulVec _ = _
    rw [← h, Matrix.fromCols_mulVec, Matrix.mulVec_add,Matrix.mulVec_mulVec,p,
      Matrix.zero_mulVec,zero_add,Matrix.mulVec_mulVec]
  rintro ⟨y,h⟩
  change (π*K).mulVec y = π.mulVec x at h
  let z := x - K.mulVec y
  have a : π.mulVec z = 0 := by
    rw [show z = x - K.mulVec y from rfl, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec,h,sub_self]
  have b : J.mulVec (L.mulVec z) = z := by
    have e := congrArg (fun m => Matrix.mulVec m z) r
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,a,
      Matrix.mulVec_zero,add_zero,Matrix.one_mulVec] at e
    exact e
  refine ⟨Sum.elim (L.mulVec z) y, (Matrix.fromCols_mulVec _ _ _).trans ?_⟩
  change J.mulVec (L.mulVec z) + K.mulVec y = x
  rw [b,show z = x - K.mulVec y from rfl,sub_add_cancel]


def select (g : A → E) := (1 : Matrix E E ℤ).submatrix g id
def inject (g : A → E) := (1 : Matrix E E ℤ).submatrix id g

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem pick (g : A → E) (K : Matrix E B ℤ) : select g * K = K.submatrix g id := by
  unfold select
  conv_lhs => rhs; rw [← Matrix.submatrix_id_id K]
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,Matrix.one_mul]

omit [Fintype A] in
theorem take (g : A → E) (h : Function.Injective g) : select g * inject g = 1 := by
  rw [pick]
  ext i j
  simp [inject,Matrix.one_apply,h.eq_iff]

omit [Fintype A] in
theorem proj_split {g : A → E} (h : Function.Injective g) : Retracts (select g).transpose :=
  ⟨(inject g).transpose,by rw [← Matrix.transpose_mul,take g h,Matrix.transpose_one]⟩

omit [DecidableEq F] in
theorem quotient_by_rest (e : A ⊕ F ≃ E) :
    QuotientRows (inject (e ∘ Sum.inl)) (select (e ∘ Sum.inr)) := by
  let a := e ∘ Sum.inl
  let b := e ∘ Sum.inr
  refine ⟨select a,inject b,take _ (e.injective.comp Sum.inl_injective),?_,?_⟩
  · rw [pick]
    ext i j
    simp [inject]
  have h : Matrix.fromCols (inject a) (inject b) = inject e := by
    ext i j
    cases j <;> rfl
  have g : Matrix.fromRows (select a) (select b) = select e := by
    ext i j
    cases i <;> rfl
  change inject a * select a + inject b * select b = 1
  rw [← Matrix.fromCols_mul_fromRows,h,g,inject,select,Matrix.submatrix_mul_equiv,
    Matrix.one_mul, Matrix.submatrix_id_id]

end SmithLayers.Tensor
