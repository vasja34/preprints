module

public import SmithLayers.Consecutive
public import SmithLayers.Bits

@[expose] public section

noncomputable section
namespace SmithLayers.Equal

open Finset SmithLayers.Integral SmithLayers.Tensor
variable {a b c d e n j k m : ℕ} {T : Mask}

def testSum (n j : ℕ) (u : Mask → ℤ) (R : Mask) : ℤ :=
  ∑ T ∈ tags n j, if T ⊆ R then u T else 0

theorem tag_extend (h : j ≤ k) : tags n j ⊆ tags n k := by
  intro T t
  obtain ⟨s,g,r⟩ := is_tag.mp t
  exact is_tag.mpr ⟨s,g,r.trans h⟩

theorem test_wide (h : j ≤ k) (u : Mask → ℤ) (R : Mask) :
    testSum n k (fun T => if T ∈ tags n j then u T else 0) R = testSum n j u R := by
  unfold testSum
  rw [← sum_subset (tag_extend h) (by intro T _ t; simp [t])]
  exact sum_congr rfl fun T t => by simp [t]

theorem test_matrix (u : Mask → ℤ) (R : ↥(layer n d)) :
    (incidence n d j).transpose.mulVec (fun T => u T.val) R = testSum n j u R.val := by
  unfold testSum
  rw [← sum_attach]
  simp [Matrix.mulVec,dotProduct,incidence]

/-- The integer coordinates on an arbitrary level are independent. -/
theorem test_dvd {m : ℤ} (e : d ≤ n) (f : j ≤ min d (n-d)) (u : Mask → ℤ)
    (h : ∀ R ∈ layer n d, m ∣ testSum n j u R) : ∀ T ∈ tags n j, m ∣ u T := by
  let k := min d (n-d)
  let v := fun T => if T ∈ tags n j then u T else 0
  have p (R : ↥(layer n d)) :
      m ∣ (incidence n d k).transpose.mulVec (fun T => v T.val) R := by
    rw [test_matrix,test_wide f]
    exact h R.val R.property
  choose x ex using p
  have g : (incidence n d k).transpose.mulVec (fun T => v T.val) = m • x := funext ex
  obtain ⟨V,_,s⟩ := bier_basis e
  have w := congrArg V.transpose.mulVec g
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,s,Matrix.transpose_one,Matrix.one_mulVec,
    Matrix.mulVec_smul] at w
  intro T t
  refine ⟨V.transpose.mulVec x ⟨T,tag_extend f t⟩,?_⟩
  simpa only [v,t,↓reduceIte,Pi.smul_apply,smul_eq_mul] using
    congrFun w (⟨T,tag_extend f t⟩ : ↥(tags n k))

/-- At low levels the standard subsets span every coefficient vector. -/
theorem test_delta (b : 2*d ≤ n) (T : Mask) :
    ∃ u : Mask → ℤ, ∀ R ∈ layer n d, testSum n d u R = if R = T then 1 else 0 := by
  have C := bier_basis (n:=n) (d:=d) (by omega)
  rw [min_eq_left (by omega : d ≤ n-d)] at C
  obtain ⟨V,v,_⟩ := C
  let z : ↥(layer n d) → ℤ := fun R => if R.val = T then 1 else 0
  let u := V.transpose.mulVec z
  let f (S : Mask) := if s : S ∈ tags n d then u ⟨S,s⟩ else 0
  have w : (fun S : ↥(tags n d) => f S.val) = u := by
    funext S
    simp [f,S.property]
  refine ⟨f,fun R r => ?_⟩
  have e := test_matrix (j:=d) f (⟨R,r⟩ : ↥(layer n d))
  rw [w] at e
  unfold u at e
  rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,v,Matrix.transpose_one,Matrix.one_mulVec] at e
  exact e.symm

end SmithLayers.Equal
