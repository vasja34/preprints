module

public import LocalHilbert.SmallTest
public import LocalHilbert.Families

/-! A plane of translations for which the general bound is strict. -/
@[expose] public section
noncomputable section
namespace LocalHilbert.Three
open Finset


theorem full {D : Mat 3} (h : ∀ i : Fin 8, i ≠ 0 → D (u i) ≠ 0) : rank D = 3 := by
  have ht : LinearMap.ker D = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    obtain ⟨i,rfl⟩ := vec_all x
    have : i = 0 := by_contra fun hi => h i hi hx
    rw [this]
    decide +kernel
  have hd := dimensions D
  rw [ht,finrank_bot,add_zero] at hd
  exact hd

theorem all_full : rank X = 3 ∧ rank Y = 3 ∧ rank (X+Y) = 3 :=
  ⟨full (fun i hi => (directions i hi).1),full (fun i hi => (directions i hi).2.1),
   full (fun i hi => (directions i hi).2.2)⟩

theorem not_closed {G H J : Mat 3} (g : G*X = 1) (h : H*Y = 1) (j : J*(X+Y) = 1) :
    G+H ≠ J := by
  obtain ⟨hx,hy,hz,hn⟩ := inverse_test
  have he {B C : Mat 3} {i} (hB : B*C = 1) (hc : C (u i) = u 1) : B (u 1) = u i := by
    rw [← hc,←mul_apply_eq_comp,hB]
    rfl
  intro eq
  apply hn
  rw [←he g hx,←he h hy,←he j hz,←LinearMap.add_apply,eq]

theorem short_tests (i : Fin tests.length) :
    rank (dyad (tests.get i).1 (tests.get i).2) = 1 := by
  obtain ⟨h,e⟩ := inputs i
  refine rank_dyad h (fun he => ?_)
  rw [he] at e
  simp at e

theorem comparison (B : Mat 3) :
    6*(hit (tr (B*X)) + hit (tr (B*Y)) + hit (tr (B*(X+Y)))) ≤ (votes tests B : ℝ) := by
  rw [←crossings_real]
  obtain ⟨i,j,k,rfl⟩ := mat_all B
  exact_mod_cast dual i j k

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem strict_mean {f : Mat 3 → H} (h : Short f 1) :
    energy f X + energy f Y + energy f (X+Y) ≤
      3 * Fintype.card (Mat 3) * (35/18 : ℝ) := by
  have ht : 6*(energy f X + energy f Y + energy f (X+Y)) ≤
      ∑ i, energy f (dyad (tests.get i).1 (tests.get i).2) := by
    have hn : 0 < (Fintype.card (Mat 3) : ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hn
    rw [test_list,mul_left_comm,mul_add (Fintype.card (Mat 3) : ℝ),
      mul_add (Fintype.card (Mat 3) : ℝ),diagonal,diagonal,diagonal,
      ←sum_add_distrib,←sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro B _
    rw [←add_mul,←add_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (comparison B) (by positivity)
  have hs : ∀ i, energy f (dyad (tests.get i).1 (tests.get i).2) ≤
      (Fintype.card (Mat 3) : ℝ) := by
    intro i
    simpa [energy] using sum_le_sum (s:=univ) fun B _ => h B _ (short_tests i)
  have hu := ht.trans (sum_le_sum fun i _ => hs i)
  rw [sum_const,card_univ,Fintype.card_fin,counts.1,nsmul_eq_mul] at hu
  push_cast at hu
  linarith only [hu]

theorem strict_sharp :
    ∃ f : Mat 3 → EuclideanSpace ℝ (Fin display.length), Short f 1 ∧
      ∀ B, dist (f (B+X)) (f B)^2 = 35/18 ∧
        dist (f (B+Y)) (f B)^2 = 35/18 ∧ dist (f (B+(X+Y))) (f B)^2 = 35/18 := by
  have h : (0:ℝ) < 36 := by norm_num
  refine ⟨picture display 36,?_,fun B => ?_⟩
  · intro A D hd
    obtain ⟨a,b,_,_,rfl⟩ := split_one hd
    obtain ⟨i,rfl⟩ := vec_all a
    obtain ⟨j,rfl⟩ := form_all b
    rw [picture_sq _ h,div_le_iff₀ h,one_mul]
    exact_mod_cast primal i j
  rw [picture_sq _ h,picture_sq _ h,picture_sq _ h,fills.1,fills.2.1,fills.2.2]
  norm_num

theorem smaller : (35/18:ℝ) < factor (Fin 4) 3 ∧ factor (Fin 4) 3 = 2 := by
  norm_num [factor,width,size]

end LocalHilbert.Three
