module

public import LocalHilbert.Ruler
public import LocalHilbert.Sharp

/-! Realization on a sphere about the actual marked centre, at any positive scale. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open SymplecticTomography SymplecticTomography.MarkedPaths
open scoped NNReal ENNReal Classical
variable (A : ArithmeticGaussianGeometry)
variable {A} {k : ℕ} {δ : ℝ}

structure Chart (a : Point A) (δ : ℝ) (k : ℕ) where
  point : Mat k → Point A
  sphere (B) : dist (point B) a = δ
  measure (B D) : dist (point B) (point D)^2 = 2*δ^2 * rank (B-D) / k

theorem charts (a : Point A) (hδ : 0 < δ) (hk : 0 < k) : Nonempty (Chart a δ k) := by
  obtain ⟨p,⟨J,hp⟩,he⟩ := a.property
  have ha : On A J a.val := ⟨p,hp,he⟩
  obtain ⟨I,hd,hb,hn⟩ := fresh_word J (2*k)
  let e := Fintype.equivOfCardEq (label_card hb hn)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd' : 0 < (k:ℝ)*Real.log 2 := by positivity
  let t : ℝ≥0 := ⟨δ / Real.sqrt (k * Real.log 2), by positivity⟩
  have ht : (t:ℝ)^2 = δ^2 / (k*Real.log 2) := by
    rw [show (t:ℝ) = δ / Real.sqrt (k * Real.log 2) from rfl,div_pow,Real.sq_sqrt hd'.le]
  have hv (B : Mat k) := stretch A.toGaussianGeometry (raw_on A e B) t
  refine ⟨fun B => inserted ha (hv B) hd,fun B => ?_,fun B D => ?_⟩
  · apply (pow_left_inj₀ dist_nonneg hδ.le two_ne_zero).mp
    rw [inserted_radius,valuation_identity_distance_under_scaling,mul_pow,ht,
      (raw_measure A hb hn e B B).1,div_mul_cancel₀ _ hd'.ne']
  · rw [inserted_dist,dist_identity,mul_pow,ht,(raw_measure A hb hn e B D).2]
    field_simp

variable {a : Point A} (q : Chart a δ k)

theorem Chart.injective (hδ : 0 < δ) (hk : 0 < k) : Function.Injective q.point := by
  intro B D h
  have he := q.measure B D
  rw [h,dist_self,zero_pow two_ne_zero] at he
  by_contra hne
  have hr : 0 < rank (B-D) := Nat.pos_of_ne_zero (fun hr =>
    hne (sub_eq_zero.mp ((rank_zero _).mp hr)))
  exact (ne_of_gt (by positivity)) he.symm

theorem Chart.step (B X : Mat k) (h : rank X = 1) :
    dist (q.point (B+X)) (q.point B)^2 = 2*δ^2/k := by
  rw [q.measure,add_sub_cancel_left,h,Nat.cast_one,mul_one]

theorem Chart.matched (hk : 0 < k) (B : Mat k) (T : Vec k ≃ₗ[Bit] Vec k) :
    dist (q.point (B+T.toLinearMap)) (q.point B)^2 = 2*δ^2 := by
  rw [q.measure,add_sub_cancel_left,←post_id T,post_rank,rank_id,
    mul_div_cancel_right₀ _ (by positivity)]

theorem patch (a : Point A) (δ : ℝ) (n : ℕ) :
    ∃ f : EuclideanSpace ℝ (Fin n) → Point A, Isometry f ∧ f 0 = a ∧
      Set.MapsTo f (Metric.ball 0 δ) (Metric.ball a δ) := by
  obtain ⟨f,hf,h⟩ := flat a n
  refine ⟨f,hf,h,fun x hx => ?_⟩
  rw [Metric.mem_ball,←h,hf.dist_eq]
  exact Metric.mem_ball.mp hx

end LocalHilbert
