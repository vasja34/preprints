module

public import SmithLayers.RowBasis

@[expose] public section

noncomputable section
namespace SmithLayers.Integral
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Measure
open scoped ENNReal

variable {G : Type} [AddCommGroup G] {a b l r : ℤ}

theorem undo_two (h : a*l + b*r = 1) (x y : G) :
    l • (a • x + b • y) - b • (l • y - r • x) = x ∧
    r • (a • x + b • y) + a • (l • y - r • x) = y := by
  have u (z : G) : l • (a • z) + r • (b • z) = z := by
    rw [← mul_smul, ← mul_smul, mul_comm l, mul_comm r, ← add_smul, h, one_smul]
  constructor
  · rw [smul_add, smul_sub, smul_comm b l, smul_comm b r]
    exact (show l • a • x + l • b • y - (l • b • y - r • b • x) =
      l • a • x + r • b • x by abel).trans (u x)
  · rw [smul_add, smul_sub, smul_comm a r, smul_comm a l]
    exact (show r • a • x + r • b • y + (l • a • y - r • a • x) =
      l • a • y + r • b • y by abel).trans (u y)

theorem gcd_test (g : ℤ) (h : a*l + b*r = 1) (x y : G) :
    ((g*a) • x = 0 ∧ (g*b) • y = 0) ↔
      g • (a • x + b • y) = 0 ∧ (g*a*b) • (l • y - r • x) = 0 := by
  constructor
  · rintro ⟨s,t⟩
    rw [smul_add, ← mul_smul, ← mul_smul, s,t,zero_add,smul_sub,smul_comm _ l,smul_comm _ r,
      show g*a*b = a*(g*b) by ring, mul_smul, t, smul_zero, smul_zero,
      show a*(g*b) = b*(g*a) by ring, mul_smul, s, smul_zero, smul_zero, sub_self]
    exact ⟨rfl,rfl⟩
  rintro ⟨s,t⟩
  obtain ⟨u,v⟩ := undo_two h x y
  constructor
  · conv_lhs => rhs; rw [← u]
    rw [smul_sub, smul_comm _ l, mul_comm g, mul_smul, s, smul_zero, smul_zero,
      ← mul_smul, mul_comm a g, t, sub_zero]
  · conv_lhs => rhs; rw [← v]
    rw [smul_add, smul_comm _ r, mul_comm g, mul_smul, s, smul_zero, smul_zero,
      ← mul_smul, show b*g*a = g*a*b by ring, t, add_zero]

variable {D : Type} [Fintype D] [DecidableEq D]

def rotate (i j : D) (a b l r : ℤ) (G : Type) [AddCommGroup G] (x : D → G) (k : D) :=
  if k = i then a • x i + b • x j else if k = j then l • x j - r • x i else x k

omit [Fintype D] in
theorem rotate_bijective {i j : D} (ne : i ≠ j) (h : a*l + b*r = 1) :
    Function.Bijective (rotate i j a b l r ℤ) := by
  have h' : l*a + (-b)*(-r) = 1 := by rw [mul_comm l,neg_mul_neg,h]
  refine Function.bijective_iff_has_inverse.mpr ⟨rotate i j l (-b) a (-r) ℤ, ?_, ?_⟩
  · intro x
    funext k
    by_cases u : k = i
    · subst k
      simpa only [rotate,ne.symm,↓reduceIte,neg_smul,sub_eq_add_neg] using (undo_two h (x i) (x j)).1
    by_cases v : k = j
    · subst k
      simpa only [rotate,ne.symm,↓reduceIte,neg_smul,sub_eq_add_neg,neg_neg,add_comm] using
        (undo_two h (x i) (x j)).2
    simp [rotate,u,v]
  · intro x
    funext k
    by_cases u : k = i
    · subst k
      simpa only [rotate,ne.symm,↓reduceIte,neg_smul,sub_eq_add_neg,neg_neg] using
        (undo_two h' (x i) (x j)).1
    by_cases v : k = j
    · subst k
      simpa only [rotate,ne.symm,↓reduceIte,neg_smul,sub_eq_add_neg,neg_neg,add_comm] using
        (undo_two h' (x i) (x j)).2
    simp [rotate,u,v]


def natDiag (q : D → ℕ) : Matrix D D ℤ := Matrix.diagonal (fun i => (q i : ℤ))

def replaceTwo (q : D → ℕ) (i j : D) (a b : ℕ) (k : D) :=
  if k = i then a else if k = j then b else q k

theorem change_two {i j : D} (ne : i ≠ j) {d a b : ℕ} (q : D → ℕ)
    (e : q i = d * a) (f : q j = d * b) (c : Nat.Coprime a b) :
    Reform (natDiag q) (natDiag (replaceTwo q i j d (d*a*b))) := by
  let l := a.gcdA b
  let r := a.gcdB b
  have h : (a : ℤ)*l + (b : ℤ)*r = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, c.gcd_eq_one, Nat.cast_one]
  have z : Natural (rotate i j a b l r) := by
    intro G H _ _ u x t
    simp [rotate,apply_ite u]
  apply z.reform (rotate_bijective ne h)
  intro G _ x
  rw [natDiag,natDiag,diagonal,diagonal,funext_iff,funext_iff]
  simp only [Pi.zero_apply]
  have t := gcd_test (d : ℤ) h (x i) (x j)
  constructor
  · intro H k
    have u := H i
    have v := H j
    rw [e,Nat.cast_mul] at u
    rw [f,Nat.cast_mul] at v
    obtain ⟨a1,b1⟩ := t.mp ⟨u,v⟩
    by_cases p : k = i
    · subst k
      simpa only [rotate,replaceTwo,↓reduceIte] using a1
    by_cases m : k = j
    · subst k
      simpa only [rotate,replaceTwo,ne.symm,↓reduceIte,Nat.cast_mul] using b1
    simpa only [rotate,replaceTwo,p,m,↓reduceIte] using H k
  intro H k
  obtain ⟨a1,b1⟩ := t.mpr (by
    constructor
    · simpa only [rotate,replaceTwo,↓reduceIte] using H i
    simpa only [rotate,replaceTwo,ne.symm,↓reduceIte,Nat.cast_mul] using H j)
  by_cases p : k = i
  · subst k
    rwa [e,Nat.cast_mul]
  by_cases m : k = j
  · subst k
    rwa [f,Nat.cast_mul]
  simpa only [rotate,replaceTwo,p,m,↓reduceIte] using H k

theorem gcd_pair (q : D → ℕ) {i j : D} (ne : i ≠ j) (a : 0 < q i) :
    let d := (q i).gcd (q j)
    ∃ w, d ∣ w ∧ Reform (natDiag q) (natDiag (replaceTwo q i j d w)) := by
  let d := (q i).gcd (q j)
  have c := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left (q j) a)
  have u : q i = d * (q i / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have v : q j = d * (q j / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  exact ⟨_, dvd_mul_of_dvd_left (dvd_mul_right _ _) _, change_two ne q u v c⟩

end SmithLayers.Integral
