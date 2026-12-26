module

public import SmithLayers.Transpose

@[expose] public section

noncomputable section
namespace SmithLayers.Integral
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Measure
open scoped ENNReal

open Finset
variable {A B D E F : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype E]
  [Fintype F] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {M : Matrix E B ℤ} {N : Matrix F D ℤ} {q : D → ℤ}

variable {k n : ℕ} {d : ℤ}

/-- A repeated row or column gives zero. Allowing repetitions makes the
multilinear expansion independent of any chosen order on the large sets. -/
def DividesAll (M : Matrix E B ℤ) (k : ℕ) (d : ℤ) :=
  ∀ (i : Fin k → E) (j : Fin k → B), d ∣ (M.submatrix i j).det

def Divisor (M : Matrix E B ℤ) (k : ℕ) (v : ℤ) :=
  0 ≤ v ∧ ∀ d : ℤ, DividesAll M k d ↔ d ∣ v

omit [Fintype B] [DecidableEq B] [Fintype F] in
theorem DividesAll.left (h : DividesAll M k d) (X : Matrix F E ℤ) :
    DividesAll (X * M) k d := by
  intro i j
  let r : Fin k → E → Fin k → ℤ := fun a b => X (i a) b • (fun z => M b (j z))
  have e : (X * M).submatrix i j = Matrix.of (fun a => ∑ b, r a b) := by
    ext a z
    simp [r, Matrix.mul_apply,Finset.sum_apply]
  rw [e]
  let f := (Matrix.detRowAlternating (R:=ℤ) (n:=Fin k)).toMultilinearMap
  change d ∣ f (fun a => ∑ b, r a b)
  rw [MultilinearMap.map_sum (α := fun _ => E) f r]
  refine dvd_sum fun y _ => ?_
  change d ∣ f (fun a => X (i a) (y a) • (M.submatrix y j) a)
  rw [f.map_smul_univ (fun a => X (i a) (y a)) (M.submatrix y j),smul_eq_mul]
  exact dvd_mul_of_dvd_right (h y j) _

omit [Fintype E] [Fintype B] [DecidableEq B] in
theorem DividesAll.transpose (h : DividesAll M k d) : DividesAll M.transpose k d := by
  intro i j
  rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
  exact h _ _

omit [Fintype E] [DecidableEq B] [Fintype D] [DecidableEq D] in
theorem DividesAll.right (h : DividesAll M k d) (X : Matrix B D ℤ) :
    DividesAll (M * X) k d := by
  have a := (h.transpose.left X.transpose).transpose
  rwa [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_transpose] at a

theorem Reform.divides (a : Reform M N) (h : DividesAll M k d) : DividesAll N k d := by
  obtain ⟨V,_,X,_,_,_,e,_⟩ := a
  exact e ▸ (h.right V).left X

theorem Reform.divisor (a : Reform M N) : Divisor M k d ↔ Divisor N k d := by
  unfold Divisor
  exact and_congr_right fun _ => forall_congr' fun x =>
    iff_congr ⟨a.divides, a.symm.divides⟩ Iff.rfl

theorem rising (f : Fin k ↪o Fin n) (i : Fin k) : i.val ≤ (f i).val := by
  cases k with
  | zero => exact i.elim0
  | succ m =>
    induction i using Fin.induction with
    | zero => simp
    | succ i h =>
      have e := f.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at *
      omega

theorem initial_dvd (q : Fin n → ℤ) (s : ∀ i j, i ≤ j → q i ∣ q j)
    (a : k ≤ n) (i : Fin k → Fin n) (h : Function.Injective i) :
    (∏ j, q (Fin.castLE a j)) ∣ ∏ j, q (i j) := by
  let t := univ.image i
  have c : t.card = k := by simp [t,card_image_of_injective _ h]
  have e : ∏ j, q (i j) = ∏ j, q (t.orderEmbOfFin c j) := by
    calc
      _ = ∏ j ∈ t, q j := (prod_image h.injOn).symm
      _ = ∏ j ∈ univ.map (t.orderEmbOfFin c).toEmbedding, q j :=
        congrArg (fun u : Finset (Fin n) => ∏ j ∈ u, q j) (map_orderEmbOfFin_univ t c).symm
      _ = _ := prod_map _ _ q
  rw [e]
  exact prod_dvd_prod_of_dvd _ _ fun j _ => s _ _ (rising (t.orderEmbOfFin c) j)



theorem diagonal_minor (q : Fin n → ℤ) (s : ∀ i j, i ≤ j → q i ∣ q j)
    (a : k ≤ n) (pos : ∀ i, 0 ≤ q i) :
    Divisor (Matrix.diagonal q) k (∏ j, q (Fin.castLE a j)) := by
  refine ⟨prod_nonneg (fun _ _ => pos _),fun b => ?_⟩
  constructor
  · intro t
    have e := t (Fin.castLE a) (Fin.castLE a)
    rw [Matrix.submatrix_diagonal _ _ (Fin.castLE_injective a), Matrix.det_diagonal] at e
    exact e
  intro t i j
  by_cases h : Function.Injective i
  · let A := (1 : Matrix (Fin n) (Fin n) ℤ).submatrix i j
    have e : (Matrix.diagonal q).submatrix i j = Matrix.of
        (fun x y => q (i x) * A x y) := by
      ext x y
      simp [A,Matrix.one_apply,Matrix.diagonal_apply]
    rw [e,Matrix.det_mul_column]
    exact dvd_mul_of_dvd_left (t.trans (initial_dvd q s a i h)) _
  obtain ⟨x,y,u,v⟩ := Function.not_injective_iff.mp h
  rw [Matrix.det_zero_of_row_eq v (by funext z; simp [Matrix.submatrix_apply,u])]
  exact dvd_zero _

theorem initial_divisor {q : Fin n → ℤ} (g : Smith M q)
    (s : ∀ i j, i ≤ j → q i ∣ q j) (a : k ≤ n) :
    Divisor M k (∏ j, q (Fin.castLE a j)) :=
  g.1.reform.divisor.mpr (diagonal_minor q s a g.2.1)


end SmithLayers.Integral
