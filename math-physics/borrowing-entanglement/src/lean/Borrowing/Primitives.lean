module

public import Borrowing.Information

@[expose] public section

/-! Primitives of powers of information are continuous at a missing label. -/
noncomputable section
namespace Borrowing
open Real Set Filter Topology Finset
variable {m n j : ℕ} {x : ℝ} {a b : Fin n → ℝ}

def atomMoment (j : ℕ) (x : ℝ) := x*(-log x)^j

theorem atom_derivative (j : ℕ) (hx : 0 < x) :
    HasDerivAt (atomMoment j) ((-log x)^j - j*(-log x)^(j-1)) x := by
  have h := (hasDerivAt_id' x).mul ((hasDerivAt_log hx.ne').neg.pow j)
  convert h using 1
  · rfl
  simp only [Pi.pow_apply,Pi.neg_apply,one_mul]
  field_simp
  ring

theorem atom_zero_bound (j : ℕ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    |atomMoment j x| ≤ √(x*((j+j).factorial:ℝ)) := by
  apply le_sqrt_of_sq_le
  rw [sq_abs,atomMoment,mul_pow,sq,sq,mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (info_moment hx hu _) hx

theorem atom_continuous (j : ℕ) : ContinuousOn (atomMoment j) (Set.Ici 0) := by
  intro x hx
  rcases (mem_Ici.mp hx).eq_or_lt with h|h
  · subst x
    have ht : Tendsto (fun y : ℝ => √(y*((j+j).factorial:ℝ))) (𝓝[≥] 0) (𝓝 0) := by
      have he : Tendsto (fun y : ℝ => y) (𝓝[≥] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [zero_mul,sqrt_zero] using (he.mul_const ((j+j).factorial:ℝ)).sqrt
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with y hy hl
    rw [show atomMoment j 0 = 0 by simp [atomMoment],sub_zero,Real.norm_eq_abs]
    exact atom_zero_bound _ hy (le_of_lt hl)
  exact (atom_derivative _ h).continuousAt.continuousWithinAt

def infoPrimitive : ℕ → ℝ → ℝ
  | 0 => fun x => x
  | j+1 => fun x => atomMoment (j+1) x + ((j:ℝ)+1)*infoPrimitive j x

theorem primitive_continuous (j : ℕ) : ContinuousOn (infoPrimitive j) (Set.Ici 0) := by
  induction j with
  | zero => exact continuousOn_id
  | succ j ih => exact (atom_continuous _).add (continuousOn_const.mul ih)

theorem primitive_derivative (j : ℕ) (hx : 0 < x) :
    HasDerivAt (infoPrimitive j) ((-log x)^j) x := by
  induction j with
  | zero => rw [pow_zero]; exact hasDerivAt_id' x
  | succ j ih =>
    convert (atom_derivative (j+1) hx).add (ih.const_mul ((j:ℝ)+1)) using 1
    · rfl
    push_cast
    ring

def sameAtoms (m : ℕ) (a b : Fin n → ℝ) :=
  ∀ j < m, ∑ i, atomMoment j (a i) = ∑ i, atomMoment j (b i)

theorem primitive_sum (h : sameAtoms m a b) (hj : j < m) :
    ∑ i, infoPrimitive j (a i) = ∑ i, infoPrimitive j (b i) := by
  induction j with
  | zero => simpa only [atomMoment,pow_zero,mul_one,infoPrimitive] using h 0 hj
  | succ j ih =>
    simp only [infoPrimitive,sum_add_distrib,← mul_sum,h (j+1) hj,ih (by omega)]

/-- Polynomial in t with an arbitrary real leading multiplier, factored over its cuts. -/
def cutProduct (c : ℝ) : List ℝ → ℝ → ℝ
  | [] => fun _ => c
  | r :: rs => fun t => (t+r)*cutProduct c rs t

theorem cut_primitive (h : sameAtoms m a b) (c : ℝ) (rs : List ℝ) (j : ℕ)
    (hj : rs.length + j < m) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Set.Ici 0) ∧
      (∀ x : ℝ, 0 < x → HasDerivAt F ((-log x)^j*cutProduct c rs (-log x)) x) ∧
      ∑ i, F (a i) = ∑ i, F (b i) := by
  induction rs generalizing j with
  | nil =>
    have hj' : j < m := by simpa using hj
    refine ⟨fun x => infoPrimitive j x * c,
      (primitive_continuous _).mul continuousOn_const,fun _ hx =>
      (primitive_derivative _ hx).mul_const c,?_⟩
    rw [← sum_mul,← sum_mul,primitive_sum h hj']
  | cons r rs ih =>
    simp only [List.length_cons] at hj
    obtain ⟨F,hF,hF',hFs⟩ := ih (j+1) (by omega)
    obtain ⟨G,hG,hG',hGs⟩ := ih j (by omega)
    refine ⟨fun x => F x + r*G x,hF.add (continuousOn_const.mul hG),?_,?_⟩
    · intro x hx
      convert (hF' _ hx).add ((hG' _ hx).const_mul r) using 1
      rw [cutProduct,pow_succ]
      ring
    simp only [sum_add_distrib,← mul_sum,hFs,hGs]

end Borrowing
