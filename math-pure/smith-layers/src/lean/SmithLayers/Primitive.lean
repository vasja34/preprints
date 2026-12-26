module

public import SmithLayers.Tensor

@[expose] public section

noncomputable section
namespace SmithLayers.Tensor
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Integral SmithLayers.Measure SmithLayers.Weighted Finset
open scoped ENNReal

variable {E B D ι : Type} [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E]

/-- Integral primitivity, in the whole free group. -/
def Primitive {A : Type} [AddCommGroup A] (H : AddSubgroup A) : Prop :=
  saturation H ≤ H

omit [DecidableEq E] in
theorem retract_primitive {M : Matrix E B ℤ} (r : Retracts M) : Primitive (columns M) := by
  obtain ⟨N,h⟩ := r
  intro x m
  obtain ⟨c,nz,y,e⟩ := (sat_iff _ _).mp m
  change M.mulVec y = c • x at e
  refine ⟨N.mulVec x,smul_right_injective (E → ℤ) nz ?_⟩
  change c • M.mulVec (N.mulVec x) = c • x
  rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← e, Matrix.mulVec_mulVec y N M, h,
    Matrix.one_mulVec]

omit [DecidableEq E] in
theorem retract_injective {M : Matrix E B ℤ} (r : Retracts M) :
    Function.Injective M.mulVec := by
  obtain ⟨N,e⟩ := r
  exact (show Function.LeftInverse N.mulVec M.mulVec from
    fun x => by rw [Matrix.mulVec_mulVec,e,Matrix.one_mulVec]).injective

omit [DecidableEq E] [Fintype E] [DecidableEq D] [DecidableEq B] in
theorem sum_columns (M : Matrix E B ℤ) (N : Matrix E D ℤ) :
    columns (Matrix.fromCols M N) = columns M ⊔ columns N := by
  ext z
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨x ∘ Sum.inl,rfl⟩,_,⟨x ∘ Sum.inr,rfl⟩,(Matrix.fromCols_mulVec M N x).symm⟩
  rintro ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
  exact ⟨Sum.elim x y,Matrix.fromCols_mulVec M N _⟩

def Separated {A : Type} [AddCommGroup A] (H K : AddSubgroup A) : Prop :=
  Disjoint H K ∧ Primitive (H ⊔ K)

omit [DecidableEq E] in
theorem separated {M : Matrix E B ℤ} {N : Matrix E D ℤ}
    (r : Retracts (Matrix.fromCols M N)) : Separated (columns M) (columns N) := by
  refine ⟨AddSubgroup.disjoint_def.mpr ?_,by rw [← sum_columns]; exact retract_primitive r⟩
  rintro _ ⟨x,rfl⟩ ⟨y,e⟩
  change N.mulVec y = M.mulVec x at e
  have a : (Sum.elim x (0 : D → ℤ)) = Sum.elim (0 : B → ℤ) y := by
    apply retract_injective r
    rw [Matrix.fromCols_mulVec,Matrix.fromCols_mulVec]
    change M.mulVec x + N.mulVec 0 = M.mulVec 0 + N.mulVec y
    rw [e,Matrix.mulVec_zero,Matrix.mulVec_zero,add_zero,zero_add]
  have h : x = 0 := funext fun i => congrFun a (.inl i)
  exact h ▸ Matrix.mulVec_zero M



def swap : Plane := Matrix.of fun i j => if i = !j then 1 else 0
def step (a : ℤ) : Plane := Matrix.of fun i j =>
  if i = j then 1 else if i then a else 0

theorem swap_sq : swap * swap = 1 := by
  ext a b
  cases a <;> cases b <;> decide

theorem step_sq (a : ℤ) : step (-a) * step a = 1 := by
  ext x y
  cases x <;> cases y <;>
    simp [step, Matrix.mul_apply]

def opposite (x : Word ι) : Word ι := fun i => !(x i)

theorem opposite_twice (x : Word ι) : opposite (opposite x) = x := by
  funext i
  simp [opposite]

theorem opposite_inj : Function.Injective (opposite (ι := ι)) :=
  Function.LeftInverse.injective opposite_twice

variable [Fintype ι] [DecidableEq ι] {L : B → Word ι} {P : D → Word ι}
  {u v : Frame ι}

omit [DecidableEq ι] [Fintype B] [DecidableEq B] in
theorem switch (u : Frame ι) (L : B → Word ι) :
    slice (fun i => u i * swap) L = slice u (opposite ∘ L) := by
  ext i j
  simp only [slice, Matrix.submatrix_apply, power, Matrix.of_apply, id_eq, Function.comp_apply]
  apply prod_congr rfl
  intro t _
  cases a : L j t <;> simp [Matrix.mul_apply, swap, opposite, a]

def Apart (L : B → Word ι) (P : D → Word ι) : Prop := ∀ b d, L b ≠ opposite (P d)

omit [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι] in
theorem joint (l : Function.Injective L) (m : Function.Injective P) (a : Apart L P) :
    Function.Injective (Sum.elim L (opposite ∘ P)) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (l h)
  · exact (a i j h).elim
  · exact (a j i h.symm).elim
  exact congrArg Sum.inr (m (opposite_inj h))

theorem separate_lines (l : Function.Injective L) (m : Function.Injective P)
    (a : Apart L P) (h : ∀ i, v i * u i = 1) :
    Separated (columns (slice u L)) (columns (slice (fun i => u i * swap) P)) := by
  rw [switch]
  apply separated
  have e : Matrix.fromCols (slice u L) (slice u (opposite ∘ P)) =
      slice u (Sum.elim L (opposite ∘ P)) := by
    ext i j
    cases j <;> rfl
  rw [e]
  exact slice_left h (joint l m a)



def first (L : B → Word ι) := slice (fun _ => 1) L
def second (L : B → Word ι) := slice (fun _ => swap) L
def third (L : B → Word ι) := slice (fun _ => step 1) L

omit [DecidableEq ι] [Fintype B] [DecidableEq B] in
theorem third_entry (L : B → Word ι) (x : Word ι) (b : B) :
    third L x b = if L b ≤ x then 1 else 0 := by
  have e (a b : Bool) : step 1 a b = if b ≤ a then 1 else 0 := by
    cases a <;> cases b <;> decide
  simp only [third,slice,Matrix.submatrix_apply,id_eq,power,Matrix.of_apply,e,
    Fintype.prod_boole,Pi.le_def]

theorem single_cuts (l : Function.Injective L) :
    Retracts (first L) ∧ Retracts (second L) ∧ Retracts (third L) :=
  ⟨slice_left (v := fun _ => 1) (fun _ => Matrix.one_mul _) l,
    slice_left (v := fun _ => swap) (fun _ => swap_sq) l,
    slice_left (v := fun _ => step (-1)) (fun _ => step_sq 1) l⟩

theorem pair_cuts (l : Function.Injective L) (d : Down L) (a : Apart L L) :
    Separated (columns (first L)) (columns (second L)) ∧
    Separated (columns (third L)) (columns (first L)) ∧
    Separated (columns (third L)) (columns (second L)) := by
  have idp (_i : ι) : (1 : Plane) * 1 = 1 := Matrix.one_mul _
  have stp (_i : ι) := step_sq 1
  have swp (_i : ι) := swap_sq
  have r0 : (step (-1) * swap) * (swap * step 1) = 1 := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ swap swap,swap_sq,Matrix.mul_one, step_sq]
  have r (_i : ι) := r0
  have t (z w : Plane) (j : z * w = 1) (_i : ι) :
      (swap * z) * (w * swap) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ z w, j, Matrix.mul_one, swap_sq]
  have ab := separate_lines (u := fun _ => 1) (v := fun _ => 1) l l a idp
  simp only [Matrix.one_mul] at ab
  have ca := separate_lines (u := fun _ => swap * step 1)
    (v := fun _ => step (-1) * swap) l l a r
  have cb := separate_lines (u := fun _ => step 1) (v := fun _ => step (-1)) l l a stp
  have s (u v : Plane) (e : ∀ x, u x false = v x false) :
      sameLine (fun _ : ι => u) (fun _ => v) := fun _ => ⟨1,by simp [e]⟩
  have E (u v w z : Plane) (p : ∀ _i : ι, w * u = 1) (q : ∀ _i : ι, z * v = 1)
      (e : ∀ x, u x false = v x false) :
      columns (slice (fun _ => u) L) = columns (slice (fun _ => v) L) :=
    change_line l d (u' := fun _ => w) (v' := fun _ => z) p q (s u v e)
      (s v u (fun i => (e i).symm))
  rw [E _ _ _ _ r stp (by decide), E _ _ _ _ (t _ _ r0) idp (by decide)] at ca
  rw [E _ _ _ _ (t _ _ (step_sq 1)) swp (by decide)] at cb
  exact ⟨ab,ca,cb⟩

end SmithLayers.Tensor
