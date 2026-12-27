module

public import LocalHilbert.FourDecode
public import LocalHilbert.Fields

/-! The two optimum values are different. The sharp maps are separate,
and a map attaining the guarantee cannot maximize the average. -/
@[expose] public section
noncomputable section
namespace LocalHilbert.Four
open Finset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {f : Mat 4 → H}

theorem weighted (h : Short f 1) (w : Weights) (p q : ℝ)
    (hw : ∀ B : Mat 4, p * hit (tr (B*1)) + q * (hit (tr (B*X)) + hit (tr (B*(1+X)))) ≤
      (totalVotes w B : ℝ)) :
    p * energy f 1 + q * (energy f X + energy f (1+X)) ≤
      (Fintype.card (Mat 4) : ℝ) * (15 * (∑ j, (w j : ℝ))) := by
  let g : ℝ := Fintype.card (Mat 4)
  have hg : 0 < g := by unfold g; positivity
  apply le_of_mul_le_mul_left _ hg
  rw [← mul_assoc g g,← sq]
  apply le_trans _ (ceiling h w)
  rw [mul_add,mul_left_comm g p,mul_left_comm g q,mul_add g]
  unfold g
  rw [diagonal,diagonal,diagonal,← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro B _
  rw [← add_mul,← mul_assoc p,← mul_assoc q,← add_mul]
  exact mul_le_mul_of_nonneg_right (hw B) (by positivity)

theorem two_bounds (h : Short f 1) :
    48 * energy f 1 + 48 * (energy f X + energy f (1+X)) ≤
      (Fintype.card (Mat 4) : ℝ) * 330 ∧
    216 * energy f 1 + 240 * (energy f X + energy f (1+X)) ≤
      (Fintype.card (Mat 4) : ℝ) * 1590 := by
  have hc (B : Mat 4) := comparison B
  constructor
  · have hw := weighted h meanTest 48 48 (fun B => by
      have e := (hc B).1
      rw [add_assoc,mul_add] at e
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,pulse_cast] using
        (Nat.cast_le (α:=ℝ)).mpr e)
    rw [← Nat.cast_sum,counts.1] at hw
    norm_num at hw
    exact hw
  · have hw := weighted h floorTest 216 240 (fun B => by
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,pulse_cast] using
        (Nat.cast_le (α:=ℝ)).mpr (hc B).2)
    rw [← Nat.cast_sum,counts.2] at hw
    norm_num at hw
    exact hw

theorem mean_bound (h : Short f 1) :
    energy f 1 + energy f X + energy f (1+X) ≤
      3 * Fintype.card (Mat 4) * (55/24 : ℝ) := by
  linarith only [(two_bounds h).1]

theorem minimum_bound (h : Short f 1) :
    ∃ D ∈ ({1,X,1+X} : Finset (Mat 4)), ∃ A, dist (f (A+D)) (f A)^2 ≤ 265/116 := by
  by_contra! he
  have hh (D) (hd : D ∈ ({1,X,1+X} : Finset (Mat 4))) :
      (Fintype.card (Mat 4):ℝ) * (265/116) < energy f D := by
    have hb := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun A _ => he D hd A)
    simpa only [sum_const,nsmul_eq_mul,card_univ,energy] using hb
  linarith only [(two_bounds h).2,hh 1 (by simp),hh X (by simp),hh (1+X) (by simp)]

theorem mean_sharp :
    ∃ F : Mat 4 → Screen, Short F 1 ∧
      ∀ A, dist (F (A+1)) (F A)^2 = 5/2 ∧ dist (F (A+X)) (F A)^2 = 35/16 ∧
        dist (F (A+(1+X))) (F A)^2 = 35/16 := by
  have h : (0:ℝ) < 96 := by norm_num
  refine ⟨signs meanMap 0 96,?_,fun A => ?_⟩
  · intro A D hd
    obtain ⟨a,b,_,_,rfl⟩ := split_one hd
    obtain ⟨i,rfl⟩ := vec_all a
    obtain ⟨j,rfl⟩ := form_all b
    rw [length_sq _ _ h,zero_mul,zero_add,div_le_iff₀ h,one_mul]
    exact_mod_cast (caps i j).1
  simp only [length_sq _ _ h,zero_mul,zero_add,partners.1,partners.2.1,partners.2.2.1]
  norm_num

theorem minimum_sharp :
    ∃ F : Mat 4 → Screen, Short F 1 ∧
      ∀ A, dist (F (A+1)) (F A)^2 = 265/116 ∧ dist (F (A+X)) (F A)^2 = 265/116 ∧
        dist (F (A+(1+X))) (F A)^2 = 265/116 := by
  have h : (0:ℝ) < 696 := by norm_num
  refine ⟨signs floorMap 30 696,?_,fun A => ?_⟩
  · intro A D hd
    obtain ⟨a,b,_,_,rfl⟩ := split_one hd
    obtain ⟨i,rfl⟩ := vec_all a
    obtain ⟨j,rfl⟩ := form_all b
    rw [length_sq _ _ h,div_le_iff₀ h,one_mul]
    exact_mod_cast (caps i j).2
  obtain ⟨ha,hb,hc⟩ := partners.2.2.2
  rw [length_sq _ _ h,length_sq _ _ h,length_sq _ _ h,ha,hb,hc]
  norm_num

theorem incompatible (h : Short f 1)
    (he : ∀ D ∈ ({1,X,1+X} : Finset (Mat 4)), ∀ A, 265/116 ≤ dist (f (A+D)) (f A)^2) :
    energy f 1 + energy f X + energy f (1+X) <
      3 * Fintype.card (Mat 4) * (55/24 : ℝ) := by
  have hh (D) (hd : D ∈ ({1,X,1+X} : Finset (Mat 4))) :
      (Fintype.card (Mat 4):ℝ) * (265/116) ≤ energy f D := by
    have hb := sum_le_sum (s:=univ) (fun A _ => he D hd A)
    simpa only [sum_const,nsmul_eq_mul,card_univ,energy] using hb
  have hg : 0 < (Fintype.card (Mat 4):ℝ) := by positivity
  linarith only [(two_bounds h).2,hg,hh X (by simp),hh (1+X) (by simp)]

theorem separation :
    (55/24 : ℝ) - 265/116 = 5/696 ∧ (5/2 + 35/16 + 35/16 : ℝ)/3 = 55/24 ∧
      55/24 < factor (GaloisField 2 2) 4 ∧ factor (GaloisField 2 2) 4 = 30/13 := by
  norm_num [factor,field_width (by decide : 0 < 2),size]

end LocalHilbert.Four
