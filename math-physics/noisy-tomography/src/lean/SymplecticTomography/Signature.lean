import SymplecticTomography.Secants

/-! A witness of the full negative index forces positivity on the unseen part. -/
noncomputable section
open Matrix Set Module

namespace SymplecticTomography.Certificate

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [LinearOrder ι]

def outer (v : Label ι) := vecMulVec v v
def values (V : μ → Label ι) (X : Form ι) : Vec μ := fun i => energy (V i) X
def syn (V : μ → Label ι) (s : Vec μ) := ∑ i, s i • outer (V i)
def M (V : μ → Label ι) : Sq μ :=
  Matrix.of fun i j => pair (J ι ℝ) (V i) (V j) ^ 2
def N (V : μ → Label ι) : Sq μ :=
  Matrix.of fun i j => (V i ⬝ᵥ V j) ^ 2

omit [Fintype ι] [LinearOrder ι] in
theorem syn_symm (V : μ → Label ι) (s : Vec μ) : (syn V s)ᵀ = syn V s := by
  simp only [syn, outer, transpose_sum, transpose_smul, transpose_vecMulVec]

theorem B_outer (X : Form ι) (v : Label ι) : B X (outer v) = energy v (turn X) := by
  rw [B, outer, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]; rfl

theorem B_generators (u v : Label ι) : B (outer u) (outer v) = pair (J ι ℝ) u v ^ 2 := by
  rw [B_outer, energy, pair, turn, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, outer, vecMulVec_mulVec, dotProduct_smul, dotProduct_comm (J ι ℝ *ᵥ v) u]
  rw [pair, sq]; rfl

theorem B_syn (X : Form ι) (V : μ → Label ι) (s : Vec μ) :
    B X (syn V s) = s ⬝ᵥ values V (turn X) := by
  have h (i : μ) := B_outer X (V i)
  unfold B at *
  simp only [syn, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, h, smul_eq_mul]
  rfl

theorem B_syn_syn (V : μ → Label ι) (s t : Vec μ) :
    B (syn V s) (syn V t) = pair (M V) s t := by
  rw [B_comm, B_syn, pair]
  congr 1
  funext i
  have he (j) : B (outer (V i)) (outer (V j)) = M V i j := B_generators _ _
  have hv : values V (turn (syn V t)) i = B (outer (V i)) (syn V t) := by
    rw [B_comm, B_outer]; rfl
  rw [hv]
  unfold B at *
  simp only [syn, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, he, smul_eq_mul]
  exact dotProduct_comm t (M V i)

theorem values_syn (V : μ → Label ι) (s : Vec μ) :
    values V (turn (syn V s)) = M V *ᵥ s := by
  funext i
  classical
  have h := B_syn_syn V (axis i) s
  rw [B_comm, B_syn, pair] at h
  simpa [axis] using h

omit [LinearOrder ι] in
theorem values_N (V : μ → Label ι) (s : Vec μ) : values V (syn V s) = N V *ᵥ s := by
  funext i
  have he (j) : trace (outer (V i) * outer (V j)) = N V i j := by
    rw [outer, outer, mul_vecMulVec, trace_vecMulVec, vecMulVec_mulVec, smul_dotProduct]
    simp only [N, of_apply, sq]; rfl
  have hv : values V (syn V s) i = trace (outer (V i) * syn V s) := by
    rw [trace_mul_comm, outer, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]; rfl
  rw [hv]
  simp only [syn, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, he, smul_eq_mul]
  exact dotProduct_comm s (N V i)

def minusPart (X : Form ι) : Parameters ι :=
  (pack (X.toBlocks₁₁ - X.toBlocks₂₂), pack (X.toBlocks₁₂ + X.toBlocks₂₁))

theorem minus_kernel {X : Form ι} (hs : Xᵀ = X) (hz : minusPart X = 0) : turn X = X := by
  let A := X.toBlocks₁₁
  let C := X.toBlocks₂₂
  let D := X.toBlocks₁₂
  let E := X.toBlocks₂₁
  have ha : Aᵀ = A := congrArg (fun T : Form ι => T.toBlocks₁₁) hs
  have hc : Cᵀ = C := congrArg (fun T : Form ι => T.toBlocks₂₂) hs
  have hd : Dᵀ = E := congrArg (fun T : Form ι => T.toBlocks₂₁) hs
  have he : Eᵀ = D := congrArg (fun T : Form ι => T.toBlocks₁₂) hs
  have h₁ : pack (A-C) = 0 := congrArg Prod.fst hz
  have h₂ : pack (D+E) = 0 := congrArg Prod.snd hz
  have ht : A = C := by
    apply sub_eq_zero.mp
    rw [← fill_pack (show (A-C)ᵀ = A-C by rw [transpose_sub, ha,hc]), h₁]; rfl
  have hu : D = -E := by
    apply eq_neg_of_add_eq_zero_left
    rw [← fill_pack (show (D+E)ᵀ = D+E by rw [transpose_add, hd,he,add_comm]), h₂]; rfl
  have hx : X = fromBlocks A D E C := (fromBlocks_toBlocks _).symm
  rw [hx,ht,hu,turn,J_transpose,J, Matrix.neg_mul, Matrix.neg_mul, fromBlocks_multiply,
    fromBlocks_multiply]
  simp
  ext (i|i) (j|j) <;> simp

def witness (V : μ → Label ι) (T : Matrix κ μ ℝ) :=
  Fintype.card κ = budget ι ∧ ∀ s : Vec κ, s ≠ 0 → pair (T * M V * Tᵀ) s s < 0

omit [Fintype ι] [LinearOrder ι] in
theorem syn_add (V : μ → Label ι) (s t : Vec μ) :
    syn V (s+t) = syn V s + syn V t := by simp [syn,add_smul,Finset.sum_add_distrib]

omit [Fintype ι] [LinearOrder ι] in
theorem syn_smul (V : μ → Label ι) (s : Vec μ) (r : ℝ) :
    syn V (r • s) = r • syn V s := by simp [syn,smul_smul,Finset.smul_sum]



def projection : Form ι →ₗ[ℝ] Parameters ι where
  toFun := minusPart
  map_add' X Y := by
    apply Prod.ext <;> funext ⟨⟨i,j⟩,_⟩
    · change (X (.inl i) (.inl j) + Y (.inl i) (.inl j)) -
        (X (.inr i) (.inr j) + Y (.inr i) (.inr j)) =
        X (.inl i) (.inl j) - X (.inr i) (.inr j) + (Y (.inl i) (.inl j) - Y (.inr i) (.inr j))
      ring
    · exact add_add_add_comm _ _ _ _
  map_smul' a X := by
    apply Prod.ext <;> funext ⟨⟨i,j⟩,_⟩
    · exact (mul_sub a (X (.inl i) (.inl j)) (X (.inr i) (.inr j))).symm
    · exact (mul_add a (X (.inl i) (.inr j)) (X (.inr i) (.inl j))).symm

theorem B_expansion (X Y : Form ι) (s : ℝ) :
    B (X + s • Y) (X + s • Y) = B X X + 2*s*B X Y + s^2*B Y Y := by
  rw [B_add, B_smul, B_comm _ X, B_comm _ Y, B_add, B_add, B_smul, B_smul, B_comm Y X]
  ring

theorem syn_pair (V : μ → Label ι) (T : Matrix κ μ ℝ) (s : Vec κ) :
    B (syn V (Tᵀ *ᵥ s)) (syn V (Tᵀ *ᵥ s)) = pair (T * M V * Tᵀ) s s := by
  rw [B_syn_syn, pair, pair, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec s,
    ← mulVec_transpose]

theorem kernel_nonneg {V : μ → Label ι} {T : Matrix κ μ ℝ}
    (hw : witness V T) {X : Form ι} (hx : Xᵀ = X) (hk : values V X = 0) :
    0 ≤ B X X := by
  by_contra! hn
  let f : (Vec κ × ℝ) →ₗ[ℝ] Form ι := {
    toFun := fun a => syn V (Tᵀ *ᵥ a.1) + a.2 • turn X
    map_add' := by
      rintro ⟨s,a⟩ ⟨t,b⟩
      simp only [Prod.fst_add,Prod.snd_add, mulVec_add, syn_add, add_smul]
      abel
    map_smul' := by
      rintro c ⟨s,a⟩
      simp only [Prod.smul_fst,Prod.smul_snd, mulVec_smul,syn_smul,smul_eq_mul,
        RingHom.id_apply, smul_add, smul_smul] }
  have h : Function.Injective (projection.comp f) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨s,a⟩ hz
    have hs : (f (s,a))ᵀ = f (s,a) := by
      change (syn V _ + a • turn X)ᵀ = _
      rw [transpose_add, transpose_smul, turn_symm hx, syn_symm]
      rfl
    have hb : 0 ≤ B (f (s,a)) (f (s,a)) := by
      rw [B, minus_kernel hs hz, ← hs]
      simpa only [froSq, hs] using fro_nonneg (f (s,a))
    change 0 ≤ B (syn V (Tᵀ *ᵥ s) + a • turn X) (syn V (Tᵀ *ᵥ s) + a • turn X) at hb
    rw [B_expansion, syn_pair, B_self_turn, B_comm _ (turn X), B_syn, turn_twice,
      hk, dotProduct_zero, mul_zero, add_zero] at hb
    by_cases hs0 : s = 0
    · subst s
      have ha : a = 0 := by
        by_contra hne
        rw [pair,zero_dotProduct,zero_add] at hb
        exact hb.not_gt (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hne) hn)
      subst a
      rfl
    · exact False.elim (hb.not_gt (add_neg_of_neg_of_nonpos (hw.2 s hs0)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn.le)))
  have hd := LinearMap.finrank_le_finrank_of_injective h
  rw [finrank_prod,finrank_prod,finrank_pi,Module.finrank_self,finrank_pi,← two_mul,up_card,hw.1] at hd
  omega

theorem separates {V : μ → Label ι} {T : Matrix κ μ ℝ} (hw : witness V T)
    {G H : Form ι} (hg : G ∈ model ι) (hh : H ∈ model ι) (he : values V G = values V H) :
    G = H := by
  by_contra hn
  apply (secant hg hh hn).not_ge
  apply kernel_nonneg hw (by rw [transpose_sub, symmetric hg.1, symmetric hh.1])
  funext i
  have h := congrFun he i
  simp only [values, energy, pair] at h
  simp only [values, energy, pair, sub_mulVec,dotProduct_sub,h,sub_self,Pi.zero_apply]

end SymplecticTomography.Certificate
