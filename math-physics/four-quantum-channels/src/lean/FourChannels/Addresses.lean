module

public import FourChannels.Readout

@[expose] public section
noncomputable section

/-! An entry oracle for the base channel. Keep one orientation per conjugate
pair, then omit one entire diagonal-output block for trace reconstruction. -/

namespace FourChannels
open Finset
open scoped MatrixOrder ComplexOrder
variable {D : Type}

def Quad.rev (x : Quad D) : Quad D := ⟨x.b,x.a,x.j,x.i⟩

def reversal (D : Type) : Equiv.Perm (Quad D) :=
  ⟨Quad.rev,Quad.rev,fun _ => rfl,fun _ => rfl⟩

def Observes (Q : Finset (Quad D)) (T U : Table D) := ∀ x ∈ Q, T x = U x

section Counting
variable [Fintype D] [LinearOrder D]

def upper (D : Type) [Fintype D] [LinearOrder D] : Finset (Quad D) :=
  univ.filter (fun x => x.a < x.b ∨ (x.a = x.b ∧ x.i ≤ x.j))

def diagonalIndices (D : Type) [Fintype D] [LinearOrder D] : Finset (D × D) :=
  univ.filter fun x => x.1 ≤ x.2

def omitted (z : D) : Finset (Quad D) :=
  (diagonalIndices D).image fun p => ⟨z,z,p.1,p.2⟩

def addresses (z : D) := upper D \ omitted z

@[simp] theorem upper_mem {x : Quad D} :
    x ∈ upper D ↔ x.a < x.b ∨ (x.a = x.b ∧ x.i ≤ x.j) := by simp [upper]

@[simp] theorem omitted_mem {z : D} {x : Quad D} :
    x ∈ omitted z ↔ x.a = z ∧ x.b = z ∧ x.i ≤ x.j := by
  obtain ⟨a,b,i,j⟩ := x
  simp [omitted,diagonalIndices]
  grind

@[simp] theorem address_mem {z : D} {x : Quad D} :
    x ∈ addresses z ↔ x.a < x.b ∨ (x.a = x.b ∧ x.a ≠ z ∧ x.i ≤ x.j) := by
  simp only [addresses, mem_sdiff, upper_mem, omitted_mem]
  grind

theorem count_diagonal :
    2*(diagonalIndices D).card = Fintype.card D ^ 2 + Fintype.card D := by
  let f (x : D × D) := if x.1 ≤ x.2 then (1:ℕ) else 0
  have e (x : D × D) :
      f x + f (Equiv.prodComm D D x) = 1 + (if x.1 = x.2 then 1 else 0) := by
    simp only [f, Equiv.prodComm_apply]
    split_ifs <;> grind
  have u := sum_congr (s₁ := univ) rfl (fun x _ => e x)
  rw [sum_add_distrib, Equiv.sum_comp (Equiv.prodComm D D), sum_add_distrib,
    Fintype.sum_prod_type (fun x : D × D => if x.1 = x.2 then (1:ℕ) else 0)] at u
  have z : (∑ i : D, ∑ j : D, if i = j then (1:ℕ) else 0) = Fintype.card D := by simp
  simp only [z] at u
  simp only [f,sum_boole,Nat.cast_id,sum_const,card_univ,nsmul_eq_mul,mul_one,
    Fintype.card_prod] at u
  simpa [diagonalIndices,two_mul,sq] using u

theorem count_upper :
    2*(upper D).card = Fintype.card D ^ 4 + Fintype.card D ^ 2 := by
  let f (x : Quad D) := if x.a < x.b ∨ (x.a = x.b ∧ x.i ≤ x.j) then (1:ℕ) else 0
  have e (x : Quad D) :
      f x + f (reversal D x) = 1 + (if x.a = x.b ∧ x.i = x.j then 1 else 0) := by
    have hr : reversal D x = ⟨x.b,x.a,x.j,x.i⟩ := rfl
    simp only [f,hr]
    split_ifs <;> grind
  have u := sum_congr (s₁ := univ) rfl (fun x _ => e x)
  have v : (univ.filter (fun x : Quad D => x.a = x.b ∧ x.i = x.j)).card =
      Fintype.card D * Fintype.card D := by
    rw [← Fintype.card_prod, ← card_univ]
    refine card_bij' (fun x _ => (x.a,x.i)) (fun y _ => Quad.diag y.1 y.2) ?_ ?_ ?_ ?_
    · simp
    · simp [Quad.diag]
    · rintro ⟨a,b,i,j⟩ h
      simp at h
      simp [Quad.diag,h]
    · simp [Quad.diag]
  rw [sum_add_distrib, Equiv.sum_comp (reversal D), sum_add_distrib] at u
  simp only [f,sum_boole,Nat.cast_id,sum_const,card_univ,nsmul_eq_mul,mul_one,v,quad_card] at u
  simpa [upper,two_mul,sq] using u

theorem count_addresses (z : D) :
    2*(addresses z).card + Fintype.card D = Fintype.card D ^ 4 := by
  have sub : omitted z ⊆ upper D := by
    intro x h
    simp only [omitted_mem] at h
    exact upper_mem.mpr (.inr ⟨h.1.trans h.2.1.symm,h.2.2⟩)
  have h := card_sdiff_add_card_eq_card sub
  have e : (omitted z).card = (diagonalIndices D).card := by
    unfold omitted
    apply card_image_of_injective
    intro x y v
    exact Prod.ext (congrArg Quad.i v) (congrArg Quad.j v)
  rw [e] at h
  unfold addresses
  have v := count_upper (D := D)
  have w := count_diagonal (D := D)
  omega

theorem complete_addresses (z : D) {T U : Table D} (h : Channel T)
    (g : Channel U) (e : Observes (addresses z) T U) : T = U := by
  have adj {V : Table D} (k : Channel V) (a b i j : D) :
      star (V ⟨b,a,j,i⟩) = V ⟨a,b,i,j⟩ :=
    k.positive.isHermitian.apply (i,a) (j,b)
  have agree (a b i j : D) (v : a ≠ b ∨ a ≠ z) : T ⟨a,b,i,j⟩ = U ⟨a,b,i,j⟩ := by
    by_cases he : (Quad.mk a b i j) ∈ addresses z
    · exact e _ he
    rw [← adj h a b i j, ← adj g a b i j]
    apply congrArg
    apply e
    simp only [address_mem] at *
    grind
  funext x
  obtain ⟨a,b,i,j⟩ := x
  by_cases ha : a ≠ b ∨ a ≠ z
  · exact agree a b i j ha
  push Not at ha
  obtain ⟨rfl,rfl⟩ := ha
  have he : ∑ c, T ⟨c,c,i,j⟩ = ∑ c, U ⟨c,c,i,j⟩ :=
    (h.trace i j).trans (g.trace i j).symm
  rw [← sum_erase_add _ _ (mem_univ a),← sum_erase_add _ (fun c => U ⟨c,c,i,j⟩) (mem_univ a)] at he
  have he' : (∑ c ∈ univ.erase a, T ⟨c,c,i,j⟩) = ∑ c ∈ univ.erase a, U ⟨c,c,i,j⟩ :=
    sum_congr rfl fun c hc => agree _ _ _ _ (Or.inr (mem_erase.mp hc).1)
  rw [he'] at he
  exact add_left_cancel he

end Counting
end FourChannels
