module

public import FourChannels.Choi
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
noncomputable section

namespace FourChannels
open Equiv Finset
open scoped MatrixOrder ComplexOrder

variable {D V W : Type}

abbrev Word (D : Type) (k : ℕ) := Fin k → D

def power (T : Table D) (k : ℕ) : Table (Word D k) :=
  fun x => ∏ l, T (x.map fun w => w l)

def square (T : Table D) : Table (D × D) := fun x => T (x.map Prod.fst) * T (x.map Prod.snd)

def cube (T : Table D) : Table (D × D × D) :=
  fun x => T (x.map Prod.fst) * T (x.map fun v => v.2.1) * T (x.map fun v => v.2.2)

def triple (D : Type) : Word D 3 ≃ D × D × D :=
  ⟨fun v => (v 0,v 1,v 2), fun v => ![v.1,v.2.1,v.2.2],
    fun v => by funext i; fin_cases i <;> rfl, fun _ => rfl⟩

@[simp] theorem power_two (T : Table D) (x : Quad (Word D 2)) :
    power T 2 x = square T (x.map (finTwoArrowEquiv D)) := by
  rw [power, Fin.prod_univ_two]
  rfl

@[simp] theorem power_three (T : Table D) (x : Quad (Word D 3)) :
    power T 3 x = cube T (x.map (triple D)) := by
  rw [power, Fin.prod_univ_three]
  rfl

@[simp] theorem square_zip (T : Table D) (x y : Quad D) :
    square T (x.zip y) = T x * T y := rfl

@[simp] theorem cube_zip (T : Table D) (x y z : Quad D) :
    cube T (x.zip (y.zip z)) = T x * T y * T z := rfl

theorem covariant_congr (T : Table D) (U : Table W) (e : D ≃ W)
    (h : ∀ x, T x = U (x.map e)) (p : Perm W) :
    Covariant T (e.symm.permCongr p) ↔ Covariant U p := by
  constructor
  · intro H x
    have z := H (x.map e.symm)
    simpa [h, Equiv.permCongr_apply] using z
  · intro H x
    rw [h, h, ← H (x.map e)]
    simp [Equiv.permCongr_apply]

def Universal (T : Table D) : Prop := ∀ k : ℕ, 0 < k → ∀ p, Covariant (power T k) p

/-- A power is a map on all matrices. On elementary tensors it acts position by position. -/
def tensor {k : ℕ} (X : Fin k → Matrix D D ℂ) : Matrix (Word D k) (Word D k) ℂ :=
  Matrix.of fun i j => ∏ l, X l (i l) (j l)

section
variable [Fintype D] {k : ℕ}

theorem operate_tensor (T : Table D) (X : Fin k → Matrix D D ℂ) :
    operate (power T k) (tensor X) = tensor (fun l => operate T (X l)) := by
  ext a b : 1
  simp only [operate_entry, power, tensor, Matrix.of_apply, Quad.map, ← prod_mul_distrib]
  rw [Fintype.prod_sum]
  simp_rw [Fintype.prod_sum]

variable [DecidableEq D]

theorem power_channel {T : Table D} (h : Channel T) (k : ℕ) : Channel (power T k) := by
  constructor
  · obtain ⟨K,hK⟩ := (pos_iff_kraus _).mp h.positive
    refine (pos_iff_kraus _).mpr ⟨fun r => tensor (fun l => K (r.1 l, r.2 l)), ?_⟩
    intro a b i j
    rw [power]
    simp only [Quad.map, hK _ _ _ _]
    rw [Fintype.prod_sum, ← Equiv.sum_comp
      (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => D) fun _ => D)]
    simp [tensor, prod_mul_distrib]
  · intro i j
    have ht := h.trace
    unfold TP at ht
    simp only [power, Quad.map]
    rw [← Fintype.prod_sum (fun l a => T ⟨a,a,i l,j l⟩)]
    simp_rw [ht]
    rw [Fintype.prod_ite_zero]
    simp [funext_iff]

end

/-- Four specified images with the same coincidences extend to a permutation. -/
theorem extend_rows {I : Type} [Finite I] (f g : I → D)
    (h : ∀ i j, f i = f j ↔ g i = g j) :
    ∃ p : Perm D, ∀ i, p (f i) = g i := by
  let u : Set.range f → D := fun x => g (Set.rangeSplitting f x)
  have hu : Function.Injective u := by
    intro x y e
    apply Subtype.ext
    simpa only [Set.apply_rangeSplitting] using
      (h (Set.rangeSplitting f x) (Set.rangeSplitting f y)).mpr e
  obtain ⟨p,hp⟩ := Perm.exists_extending_pair _ _ Subtype.val_injective hu
  refine ⟨p,fun i => ?_⟩
  apply (hp (Set.rangeFactorization f i)).trans
  exact (h _ _).mp (Set.apply_rangeSplitting _ _)

theorem Same.extend {x y : Quad D} (h : Same x y) : ∃ p : Perm D, x.map p = y := by
  have he : ∀ i j : Fin 4, ![x.a,x.b,x.i,x.j] i = ![x.a,x.b,x.i,x.j] j ↔
      ![y.a,y.b,y.i,y.j] i = ![y.a,y.b,y.i,y.j] j := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  obtain ⟨p,hp⟩ := extend_rows _ _ he
  refine ⟨p,?_⟩
  change Quad.mk (p x.a) (p x.b) (p x.i) (p x.j) = y
  rw [show p x.a = y.a from hp 0, show p x.b = y.b from hp 1,
    show p x.i = y.i from hp 2, show p x.j = y.j from hp 3]

/-- Coverage is a property of a subgroup, independent of any particular coefficient. -/
def Covers (H : Subgroup (Perm W)) : Prop :=
  ∀ x y : Quad W, Same x y → ∃ p ∈ H, x.map p = y

theorem covers_of_all {H : Subgroup (Perm W)} (h : ∀ p, p ∈ H) : Covers H := by
  intro x y hs
  obtain ⟨p,hp⟩ := hs.extend
  exact ⟨p,h p,hp⟩

end FourChannels
