module

public import FourChannels.Classification

@[expose] public section
noncomputable section

namespace FourChannels
open Equiv Kind
open scoped MatrixOrder ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D]

def mix (U V : Table D) : Table D := fun x => (U x + V x) / 2

def relabel (p : Perm D) : Table D :=
  fun x => if x.a = p x.i ∧ x.b = p x.j then 1 else 0

def prepare (z : D) : Table D :=
  fun x => if x.a = z ∧ x.b = z ∧ x.i = x.j then 1 else 0

theorem mix_channel {U V : Table D} (h : Channel U) (k : Channel V) : Channel (mix U V) := by
  constructor
  · have he : choi (mix U V) = (1/2 : ℝ) • (choi U + choi V) := by
      ext x y : 1
      simp [choi, mix, Complex.real_smul]
      ring
    rw [he]
    exact (h.positive.add k.positive).smul (by norm_num)
  · intro i j
    simp only [mix,← Finset.sum_div,Finset.sum_add_distrib,h.trace i j,k.trace i j]
    ring

theorem relabel_channel (p : Perm D) : Channel (relabel p) := by
  let v : D × D → ℂ := fun x => if x.2 = p x.1 then 1 else 0
  have he : choi (relabel p) = Matrix.vecMulVec v (star v) := by
    ext x y : 1
    simp [choi, relabel, Matrix.vecMulVec_apply, v, ite_and]
    split_ifs <;> rfl
  constructor
  · rw [he]
    exact Matrix.posSemidef_vecMulVec_self_star v
  · intro i j
    simp [relabel, ite_and]

theorem prepare_channel (z : D) : Channel (prepare z) := by
  let v : D × D → ℂ := fun x => if x.2 = z then 1 else 0
  have he : choi (prepare z) = Matrix.diagonal v := by
    ext ⟨i,a⟩ ⟨j,b⟩ : 1
    simp [choi, prepare, Matrix.diagonal_apply, v]
    split_ifs <;> grind
  constructor
  · rw [he, Matrix.posSemidef_diagonal_iff]
    intro x
    simp only [v]
    split <;> simp
  · intro i j
    simp [prepare,ite_and]

omit [Fintype D] in
theorem relabel_action (p : Perm D) (i j a b : D) :
    relabel p ⟨a,b,i,j⟩ = act p (Matrix.single i j 1) a b := by
  rw [act_unit,Matrix.single_apply]
  simp [relabel,eq_comm]

omit [Fintype D] [DecidableEq D] in
theorem power_one (U : Table D) (x : Quad (Word D 1)) :
    power U 1 x = U (x.map (fun v => v 0)) := by simp [power]

def singletonWord (D : Type) : Word D 1 ≃ D :=
  ⟨fun w => w 0, fun x _ => x, fun w => by funext i; fin_cases i; rfl, fun _ => rfl⟩

omit [Fintype D] [DecidableEq D] in
theorem one_copy {U : Table D} (h : ∀ p, Covariant U p) :
    ∀ p, Covariant (power U 1) p := by
  intro p
  let e := singletonWord D
  have he : e.symm.permCongr (e.permCongr p) = p := by
    ext x : 1
    simp [Equiv.permCongr_apply]
  rw [← he]
  exact (covariant_congr _ _ e (power_one U) _).mpr (h _)

def partialDephase (D : Type) [Fintype D] [DecidableEq D] : Table D :=
  mix (standard D identity) (standard D dephase)

theorem one_obstruction [Nontrivial D] :
    Channel (partialDephase D) ∧ (∀ p, Covariant (power (partialDephase D) 1) p) ∧
    ¬ Listed (partialDephase D) := by
  refine ⟨mix_channel (standard_channel _) (standard_channel _),one_copy ?_,?_⟩
  · intro p x
    unfold partialDephase mix
    rw [standard_covariant _ p x,standard_covariant _ p x]
  · obtain ⟨z,w,hn⟩ := exists_pair_ne D
    rintro ⟨e,he⟩
    have a := congrFun he ⟨z,w,z,w⟩
    cases e <;> norm_num [partialDephase,mix,standard,hn] at a

def applyAll (p : Perm D) (k : ℕ) : Perm (Word D k) :=
  ⟨fun v l => p (v l),fun v l => p.symm (v l),
    fun v => by funext l; simp,fun v => by funext l; simp⟩

omit [Fintype D] in
theorem relabel_power (p : Perm D) (k : ℕ) :
    power (relabel p) k = relabel (applyAll p k) := by
  funext x
  simp only [power, relabel, Quad.map]
  erw [product_indicator]
  simp [forall_and, funext_iff, applyAll]

omit [Fintype D] in
theorem prepare_power (z : D) (k : ℕ) :
    power (prepare z) k = prepare (fun _ => z) := by
  funext x
  simp only [power, prepare, Quad.map]
  erw [product_indicator]
  simp [forall_and, funext_iff]

omit [Fintype D] in
theorem prepare_fixed {z : D} {p : Perm D} (h : p z = z) : Covariant (prepare z) p := by
  intro x
  have e (a : D) : p a = z ↔ a = z := by rw [← h, p.injective.eq_iff, h]
  simp [prepare,Quad.map,e]

omit [Fintype D] in
theorem relabel_commute {p q : Perm D} (h : q * p = p * q) :
    Covariant (relabel p) q := by
  intro x
  have e (a : D) : p (q a) = q (p a) := congrArg (fun f : Perm D => f a) h.symm
  simp [relabel,Quad.map,e]

end FourChannels
