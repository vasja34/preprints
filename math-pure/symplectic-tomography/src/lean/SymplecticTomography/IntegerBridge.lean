import SymplecticTomography.Integer

/-! Transfer of the closed integer comparisons to real matrices. -/
noncomputable section
open Matrix
namespace SymplecticTomography.Certificate.IntegerTest

variable {g n p d : ℕ} {v : Fin n → Grid (Phase (Fin g))}

def liftZ (X : Table n d) := X.map (Int.castRingHom ℝ)
def liftRow (w : Row n) : Vec (Fin n) := fun i => w i

theorem all_iff {f : Fin n → Bool} : allFin n f = true ↔ ∀ i, f i = true := by
  simp [allFin, List.all_eq_true, List.mem_ofFn]

theorem same_iff {A B : Table n d} : same A B = true ↔ A = B := by
  simp only [same,all_iff,beq_iff_eq,Matrix.ext_iff]

theorem mul_eq (X : Table n p) (Y : Table p d) :
    liftZ (mul X Y) = liftZ X * liftZ Y := by
  have he : mul X Y = X * Y := by ext; simp [mul,zsum,List.sum_ofFn,Matrix.mul_apply]
  rw [he,liftZ,Matrix.map_mul]; rfl

theorem w_eq (v : Fin n → Grid (Phase (Fin g))) (i : Fin n) :
    liftRow (weight v) i = normSq (realLabel (v i)) := by
  simp only [liftRow,weight,zsum,List.sum_ofFn, Finset.sum_add_distrib,normSq,
    Fintype.sum_sum_type,realLabel,Int.cast_add,Int.cast_sum,Int.cast_pow]

theorem skew_eq (v : Fin n → Grid (Phase (Fin g))) :
    liftZ (skew v) = M (fun i => realLabel (v i)) := by
  ext i j
  simp only [liftZ,skew,Matrix.map_apply,Int.coe_castRingHom,of_apply,M,pair,J,fromBlocks_mulVec,
    Matrix.zero_mulVec,Matrix.one_mulVec,Matrix.neg_mulVec,add_zero,zero_add,dotProduct,
    Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,Function.comp_apply,
    zsum,List.sum_ofFn,Int.cast_pow,Int.cast_sum,Int.cast_sub,Int.cast_mul,realLabel,
    Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
  ring

theorem plain_eq (v : Fin n → Grid (Phase (Fin g))) :
    liftZ (plain v) = N (fun i => realLabel (v i)) := by
  ext i j
  simp only [liftZ,plain,Matrix.map_apply,Int.coe_castRingHom,of_apply,N,dotProduct,
    Fintype.sum_sum_type, zsum,List.sum_ofFn,Int.cast_pow,Int.cast_sum,Int.cast_add,Int.cast_mul,
    realLabel, Finset.sum_add_distrib]

theorem trace_eq (X : Table n n) : (ztrace X : ℝ) = trace (liftZ X) := by
  simp [ztrace,zsum,List.sum_ofFn,trace,liftZ]

theorem squares_eq (X : Table n n) : (zsquares X : ℝ) = froSq (liftZ X) := by
  simp [zsquares,zsum,List.sum_ofFn,fro_sum,liftZ]

theorem zweight_eq (w : Row n) (X : Table n n) :
    liftZ (zweight w X) = weighted (liftRow w) (liftZ X) := by
  ext i j
  simp [liftZ, zweight, weighted, liftRow, mul_diagonal, diagonal_mul]

theorem neg_sound {X : Table d d} (h : negDiag X = true) (s : Vec (Fin d)) (hs : s ≠ 0) :
    pair (liftZ X) s s < 0 := by
  simp only [negDiag,all_iff] at h
  let diag : Vec (Fin d) := fun i => -(X i i : ℝ)
  have hp : ∀ i, 0 < diag i := by
    intro i
    have hi := h i i
    simp at hi
    exact neg_pos.mpr (Int.cast_lt_zero.mpr hi)
  have he : liftZ X = -(diagonal diag) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [liftZ,diag]
    · have hz := h i j
      simp [hij] at hz
      simp [liftZ,hz,hij]
  have ht := pair_pos (PosDef.diagonal hp) hs
  rw [he,pair,neg_mulVec,dotProduct_neg,neg_lt_zero]
  exact ht

theorem inverse_sound {X : Table n n} {f : ℤ} (hf : 0 < f)
    (h : same (mul (skew v) X) (Matrix.of fun i j => if i = j then f else 0) = true) :
    M (fun i => realLabel (v i)) * ((f : ℝ)⁻¹ • liftZ X) = 1 := by
  have he := congrArg liftZ (same_iff.mp h)
  rw [mul_eq,skew_eq] at he
  rw [Matrix.mul_smul,he]
  have hne : (f : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
  ext i j
  by_cases hi : i = j <;> simp [liftZ,Matrix.one_apply,hi,hne]

theorem witness_sound {T : Table d n} (hd : d = g*(g+1))
    (h : negDiag (mul (mul T (skew v)) Tᵀ) = true) :
    witness (fun i => realLabel (v i)) (liftZ T) := by
  refine ⟨by simp [budget,hd],fun s hs => ?_⟩
  have hm := neg_sound h s hs
  rw [mul_eq,mul_eq,skew_eq] at hm
  exact hm

end SymplecticTomography.Certificate.IntegerTest
