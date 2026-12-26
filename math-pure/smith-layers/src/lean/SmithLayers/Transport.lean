module

public import SmithLayers.Copies
public import SmithLayers.Saturation

@[expose] public section

noncomputable section
namespace SmithLayers.Measure
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open scoped ENNReal

variable {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]

def putCol (I : Type) [DecidableEq I] (b : B) : Matrix (I × B) I ℤ :=
  Matrix.of fun ij i => if ij = (i,b) then 1 else 0

def getCol (I : Type) [DecidableEq I] (b : B) : Matrix I (I × B) ℤ :=
  Matrix.of fun i jk => if jk = (i,b) then 1 else 0

variable {R : Type} [CommRing R] {W : Type} [AddCommGroup W] [Module R W]

omit [Fintype B] in
theorem put_eval (x : I → W) (b c : B) :
    (fun i => arithmeticAction W (intMatrixCast R (putCol I b)) x (i,c)) =
      if c = b then x else 0 := by
  funext i
  by_cases e : c = b <;> simp [arithmetic_action_eq_sum, intMatrixCast, putCol, e]

theorem get_eval (x : I × B → W) (b : B) :
    arithmeticAction W (intMatrixCast R (getCol I b)) x = (fun i => x (i,b)) := by
  funext i
  simp [arithmetic_action_eq_sum, intMatrixCast, getCol]

variable {M : SubmoduleSystem.{0} R}

theorem put_le (S : M.Sub I) (b : B) :
    S.map (intMatrixCast R (putCol I b)) ≤ copies B S := by
  rintro _ ⟨x,hx,rfl⟩
  apply Sub.submodule_system_iff.mpr
  intro c
  rw [put_eval]
  split
  · exact hx
  · exact S.1.zero_mem

theorem get_le (S : M.Sub I) (b : B) :
    (copies B S).map (intMatrixCast R (getCol I b)) ≤ S := by
  rintro _ ⟨x,hx,rfl⟩
  rw [get_eval]
  exact Sub.submodule_system_iff.mp hx b

/-- The two directions use coordinate projections and sums of insertions.
No claim about arbitrary preservation of joins is needed. -/
theorem commute_copies (M : SubmoduleSystem.{0} R)
    (N : SubmoduleSystem.{0} ℚ)
    (f : ∀ {J : Type} [Fintype J], N.Sub J →o M.Sub J)
    (maps : ∀ {J K : Type} [Fintype J] [Fintype K] (t : Matrix K J ℤ) (S : N.Sub J),
      (f S).map (intMatrixCast R t) ≤ f (S.map (intMatrixCast ℚ t))) (S : N.Sub I) :
    f (copies B S) = copies B (f S) := by
  apply le_antisymm
  · intro x hx
    apply Sub.submodule_system_iff.mpr
    intro b
    rw [← get_eval (R := R)]
    exact ((maps (getCol I b) (copies B S)).trans (f.monotone (get_le S b)))
      ⟨x, hx, rfl⟩
  intro x hx
  let y := fun b => arithmeticAction M.W (intMatrixCast R (putCol I b)) (fun i => x (i,b))
  have e : ∑ b, y b = x := by
    funext ⟨i,c⟩
    rw [Finset.sum_apply, Finset.sum_eq_single c]
    · exact congrFun ((put_eval (R := R) (fun j => x (j,c)) c c).trans (ite_eq_left rfl)) i
    · intro b _ hb
      exact congrFun ((put_eval (R := R) (fun j => x (j,b)) b c).trans (ite_eq_right (Ne.symm hb))) i
    · simp
  rw [← e]
  refine (f _).1.sum_mem ?_
  intro b _
  exact ((maps (putCol I b) S).trans (f.monotone (put_le S b)))
    ⟨_, Sub.submodule_system_iff.mp hx b, rfl⟩

variable {D : Data} (h : Arithmetic D) (p : Nat.Primes)

omit [DecidableEq I] [DecidableEq B] in
theorem origin_copies : (D.T p).o.pow (I × B) = copies B ((D.T p).o.pow I) := by
  apply Sub.ext
  intro x
  rw [Sub.aeval_mem_submodule_fix_sub, copies, Sub.submodule_system_iff]
  exact ⟨fun a b => Sub.aeval_mem_submodule_fix_sub.mpr fun i => a (i,b),
    fun a ib => Sub.aeval_mem_submodule_fix_sub.mp (a ib.2) ib.1⟩

theorem scalar_copies (S : M.Sub I) (q : R) :
    (copies B S).map (mulId (I × B) q) = copies B (S.map (mulId I q)) := by
  apply Sub.ext
  intro x
  rw [Sub.spec_iff_top, copies, copies, Sub.submodule_system_iff]
  simp only [Sub.spec_iff_top, Sub.submodule_system_iff, act_scalar_identity]
  constructor
  · rintro ⟨y,hy,rfl⟩ b
    exact ⟨_,hy b,rfl⟩
  · intro a
    choose y hy e using a
    exact ⟨fun ib => y ib.2 ib.1, hy, funext fun ib => congrFun (e ib.2) ib.1⟩

include h

theorem floors (n : ℕ) : floorAt D p (I × B) n = copies B (floorAt D p I n) := by
  rw [← step_floor h p, ← step_floor h p, origin_copies, scalar_copies]

theorem sp_copies (S : D.q.M.Sub I) :
    D.sp p (copies B S) = copies B (D.sp p S) := by
  refine commute_copies (D.T p).toSubmoduleSystem D.q.M.toSubmoduleSystem (D.sp p) ?_ S
  intro J K _ _ t V
  rw [cast_self]
  exact (h.places p).image t V

theorem red_copies (S : D.q.M.Sub I) :
    D.red p (copies B S) = copies B (D.red p S) :=
  commute_copies _ _ (D.red p) (fun t V => ((h.reductions p).defect t V).1) S

end SmithLayers.Measure
