module

public import SmithLayers.Scale
public import SmithLayers.Counts
public import SmithLayers.Minors

@[expose] public section

noncomputable section
namespace SmithLayers.Extra
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Integral SmithLayers.Measure SmithLayers.Weighted Finset
open scoped ENNReal

/-- The entries are indexed first by d, then by j, with the first
coordinate at j = 0.  The finite lists used for the two products are the
ones printed with the example. -/
def array (m n : ℕ) (x : List (List ℤ)) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => (x.getD i.val []).getD j.val 0

def table := array 4 10 Five.cut
def basis := array 4 4 Five.basis
def recov := array 10 4 Five.recover
def expand := array 4 10 Five.expand

set_option maxRecDepth 8000 in
theorem certificate : table * recov = basis ∧ basis * expand = table := by
  rw [← Matrix.ext_iff,← Matrix.ext_iff]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  decide +kernel

def row : Fin 10 → Pairs 4 :=
  ![⟨0,0⟩,⟨1,0⟩,⟨1,1⟩,⟨2,0⟩,⟨2,1⟩,⟨2,2⟩,⟨3,0⟩,⟨3,1⟩,⟨3,2⟩,⟨3,3⟩]

def col : Fin 4 → Tails Unit := ![.inl 0,.inl 1,.inl 2,.inr ()]

theorem row_bij : Function.Bijective row := by
  rw [Fintype.bijective_iff_injective_and_card, pair_count, Fintype.card_fin]
  exact ⟨by unfold Function.Injective; decide +kernel,by decide⟩

theorem col_bij : Function.Bijective col := by
  rw [Fintype.bijective_iff_injective_and_card, Fintype.card_sum,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_unit]
  exact ⟨by unfold Function.Injective; decide,by decide⟩

def pairs (d : ℕ) (_ : Unit) : ℤ := d.choose 2

def affine (c : ℤ) (a : ℕ) (d : ℕ) (_ : Unit) : ℤ :=
  c + 3^a * (d.choose 2 : ℤ)

set_option maxRecDepth 8000 in
theorem emitted : (panel 4 pairs).submatrix row col = table.transpose := by
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  decide +kernel

variable {G : Type} [AddCommGroup G]

theorem act_table (w : Tails Unit → G) :
    act (panel 4 pairs) w = 0 ↔ act table.transpose (w ∘ col) = 0 := by
  rw [← emitted]
  have e : act ((panel 4 pairs).submatrix row col) (w ∘ col) =
      act (panel 4 pairs) w ∘ row := by
    funext i
    exact (Equiv.ofBijective col col_bij).sum_comp (fun j => panel 4 pairs (row i) j • w j)
  rw [e]
  exact ⟨fun h => by rw [h]; rfl,fun h => funext fun i => by
    obtain ⟨j,rfl⟩ := row_bij.2 i
    exact congrFun h j⟩

theorem act_basis (x : Fin 4 → G) :
    act table.transpose x = 0 ↔ act basis.transpose x = 0 := by
  constructor
  · intro h
    rw [← certificate.1,Matrix.transpose_mul,← compose,h,act_zero]
  intro h
  rw [← certificate.2,Matrix.transpose_mul,← compose,h,act_zero]

theorem basis_test (x : Fin 4 → G) :
    act basis.transpose x = 0 ↔ (5:ℕ) • x 0 = 0 ∧ (30:ℕ) • x 1 = 0 ∧
      (5:ℕ) • (x 1 + x 2) = 0 ∧ (20:ℕ) • x 1 + (3:ℕ) • x 3 = 0 := by
  have e : basis.transpose = !![5,0,0,0;0,30,0,0;0,5,5,0;0,20,0,3] := by
    rw [← Matrix.ext_iff]
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    decide +kernel
  rw [e]
  simp [funext_iff,Fin.forall_fin_succ,act,Fin.sum_univ_four,smul_add]
  norm_cast



def raised (c : ℤ) (a : ℕ) (x : Tails Unit → G) : Tails Unit → G :=
  Sum.elim ![x (.inl 0), x (.inl 1) + c • x (.inr ()), x (.inl 2)]
    (fun _ => (3^a : ℕ) • x (.inr ()))

theorem affine_rows (c : ℤ) (a : ℕ) (x : Tails Unit → G) :
    act (panel 4 (affine c a)) x = 0 ↔ act (panel 4 pairs) (raised c a x) = 0 := by
  have w (d) : value 4 (affine c a) x d = value 4 pairs (raised c a x) d := by
    simp only [value,affine,raised,pairs,Fintype.sum_unique, Sum.elim_inl,
      Matrix.cons_val_one,Sum.elim_inr]
    rw [add_smul, mul_smul,show (3 : ℤ)^a = Nat.cast (3^a : ℕ) by simp,natCast_zsmul,
      natCast_zsmul, natCast_zsmul, smul_comm ((3:ℕ)^a) (d.choose 2)]
    simp [show (default : Unit) = () from rfl]
    abel
  rw [panel_test,panel_test,funext w]
  rfl

theorem affine_conditions (c : ℤ) (a : ℕ) (x : Tails Unit → G) :
    let y := x (.inl 1) + c • x (.inr ())
    act (panel 4 (affine c a)) x = 0 ↔ (5:ℕ) • x (.inl 0) = 0 ∧
      (30:ℕ) • y = 0 ∧ (5:ℕ) • (y + x (.inl 2)) = 0 ∧
        (20:ℕ) • y + (3^(a+1) : ℕ) • x (.inr ()) = 0 := by
  rw [affine_rows,act_table,act_basis,basis_test,pow_succ',mul_smul]
  rfl


end SmithLayers.Extra
