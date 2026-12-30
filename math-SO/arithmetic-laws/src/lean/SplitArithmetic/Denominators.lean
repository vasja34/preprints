import SplitArithmetic.Parity

/-! The rational lift uses one positive common multiplier for the whole
operator. No scaling is done separately on different inputs. -/
namespace SplitArithmetic.Flag
open Matrix Module
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type} [AddCommGroup W] [Module ℚ W]

abbrev Space (ι : Type) := ι → ℚ

def rational (M : ArrayZ ι) : End ℚ (Space ι) := toLin' (M.map (Int.castRingHom ℚ))
def rationalB (P : ArrayZ ι) : End ℚ (Space ι) := 1-rational P

theorem rational_mul (M N : ArrayZ ι) : rational (M*N) = rational M * rational N := by
  rw [rational,Matrix.map_mul]
  exact mulVecLin_mul _ _

theorem rational_one : rational (1:ArrayZ ι) = 1 := by
  have e : (1:ArrayZ ι).map (Int.castRingHom ℚ) = 1 := by
    ext i j; simp [Matrix.one_apply]
  rw [rational,e]
  exact mulVecLin_one

theorem rational_add (M N : ArrayZ ι) : rational (M+N) = rational M + rational N := by
  have e : (M+N).map (Int.castRingHom ℚ) =
      M.map (Int.castRingHom ℚ)+N.map (Int.castRingHom ℚ) := by ext i j; simp
  rw [rational,e,map_add];rfl

theorem rational_neg (M : ArrayZ ι) : rational (-M) = -rational M := by
  have e : (-M).map (Int.castRingHom ℚ) = -M.map (Int.castRingHom ℚ) := by ext i j; simp
  rw [rational,e,map_neg];rfl

theorem rational_faithful : Function.Injective (rational : ArrayZ ι → _) := by
  intro M N e
  apply (Matrix.map_injective (Int.cast_injective (α:=ℚ)))
  exact toLin'.injective e

theorem rationals_commute (M P : ArrayZ ι) :
    Commute (rational M) (rationalB P) ↔ M*P=P*M := by
  unfold Commute SemiconjBy rationalB
  rw [mul_sub,sub_mul,mul_one,one_mul,sub_right_inj,← rational_mul,← rational_mul]
  exact rational_faithful.eq_iff

omit [DecidableEq ι] in
theorem clear_vector (v : ι → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ x : Col ι, ∀ i, (x i:ℚ) = d * v i := by
  let d := ∏ i, (v i).den
  have h (i : ι) : ∃ x : ℤ, (x:ℚ) = d * v i := by
    obtain ⟨k,e⟩ := Finset.dvd_prod_of_mem (fun i => (v i).den) (Finset.mem_univ i)
    exact ⟨(k:ℤ)*(v i).num,by rw [show d = _ from e,Nat.cast_mul,mul_comm (↑(v i).den:ℚ),
      mul_assoc,Rat.den_mul_eq_num,Int.cast_mul,Int.cast_natCast]⟩
  choose f a using h
  exact ⟨d,Finset.prod_pos (fun _ _ => Rat.den_pos _),f,a⟩

theorem clear_denominators (F : End ℚ (Space ι)) :
    ∃ d : ℕ, 0 < d ∧ ∃ M : ArrayZ ι, rational M = (d:ℚ) • F := by
  let N := toLin'.symm F
  obtain ⟨d,u,x,g⟩ := clear_vector (fun j : ι × ι => N j.1 j.2)
  let M : ArrayZ ι := Matrix.of fun i j => x (i,j)
  have e : M.map (Int.castRingHom ℚ) = (d:ℚ) • N := by
    ext i j
    exact g (i,j)
  refine ⟨d,u,M,?_⟩
  rw [rational,e,map_smul,show toLin' N = F from toLin'.apply_symm_apply F]

end SplitArithmetic.Flag
