module

public import GaussianGroups.Trees

@[expose] public section
noncomputable section
namespace GaussianGroups

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

/-- The splitting premise follows from the actual ranks of all small joins. -/
theorem independent_spans {ι L : Type*} [DecidableEq ι] [CompleteRankLattice L]
    {P : ι → L} {h : ℕ} (ranks : ∀ S : Finset ι, S.card ≤ h → val (S.sup P) = S.card) :
    localSplitting P h := by
  intro S T hst
  have hs := (Finset.card_le_card (Finset.subset_union_left (s₁ := S) (s₂ := T))).trans hst
  have ht := (Finset.card_le_card (Finset.subset_union_right (s₁ := S) (s₂ := T))).trans hst
  have hi := (Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := T))).trans hs
  have e := val_sup_add_val_inf (S.sup P) (T.sup P)
  rw [← Finset.sup_union, ranks _ hst,ranks _ hs,ranks _ ht] at e
  have inc : (S ∩ T).sup P ≤ S.sup P ⊓ T.sup P :=
    le_inf (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right)
  have q : ((S ∪ T).card : ℝ) + (S ∩ T).card = S.card + (T.card:ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter S T
  have eq : val ((S ∩ T).sup P) = val (S.sup P ⊓ T.sup P) := by
    rw [ranks _ hi]
    linarith
  by_contra bad
  exact (strict (lt_of_le_not_ge inc bad)).ne eq

variable {α : Type*} [Fintype α]

def squareDistance (x y : α → ℝ) := ∑ i, (x i - y i)^2

theorem coordinate_cap {x y lo B : ℝ} (h : |x-y| ≤ B) (hx : lo ≤ x) (hy : lo ≤ y) :
    (x-y)^2 ≤ B * ((x-lo) + (y-lo)) := by
  have k : |x-y| ≤ (x-lo)+(y-lo) := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← sq_abs (x-y),sq]
  exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

/-- The common lower flag gives the same budget for both deviations. -/
theorem trace_cap (x y lo : α → ℝ) {B D M : ℝ} (hB : 0 ≤ B)
    (tx : ∑ i, x i = M) (ty : ∑ i, y i = M) (floorBound : M-D ≤ ∑ i, lo i)
    (hx : ∀ i, lo i ≤ x i) (hy : ∀ i, lo i ≤ y i)
    (height : ∀ i, |x i-y i| ≤ B) :
    squareDistance x y ≤ 2 * D * min D B := by
  have sx : ∑ i, (x i-lo i) ≤ D := by rw [Finset.sum_sub_distrib,tx];linarith
  have sy : ∑ i, (y i-lo i) ≤ D := by rw [Finset.sum_sub_distrib,ty];linarith
  have hx0 : ∀ i, 0 ≤ x i-lo i := fun i => sub_nonneg.mpr (hx i)
  have hy0 : ∀ i, 0 ≤ y i-lo i := fun i => sub_nonneg.mpr (hy i)
  have hd := (Finset.sum_nonneg (s := Finset.univ) (fun i _ => hx0 i)).trans sx
  have ht : ∀ i, |x i-y i| ≤ min D B := by
    intro i
    have a := (Finset.single_le_sum (fun k _ => hx0 k) (Finset.mem_univ i)).trans sx
    have b := (Finset.single_le_sum (fun k _ => hy0 k) (Finset.mem_univ i)).trans sy
    exact le_min (abs_le.mpr ⟨by linarith [hx i],by linarith [hy i]⟩) (height i)
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => coordinate_cap (ht i) (hx i) (hy i))).trans ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib,mul_comm (min D B)]
  exact mul_le_mul_of_nonneg_right (by linarith) (le_min hd hB)

theorem circuit_upper {h : ℝ} (hh : 0 < h) :
    2 * ((h+1-h)/(h+1)) * ((h+1-h)/(h+1)) = 2/(h+1)^2 := by
  field_simp
  ring

theorem disjoint_groups {j h : ℝ} :
    j * (2/(h+j)-1/(h+j))^2 + j * (1/(h+j)-2/(h+j))^2 = 2*j/(h+j)^2 := by
  rw [div_eq_mul_inv (2*j),←inv_pow]
  ring

theorem block_distance (m d : α → ℝ) {a E : ℝ} (nonneg : ∀ i, 0 ≤ m i)
    (unit : ∑ i, m i ≤ 1) (localBound : ∀ i, d i ^ 2 ≤ (a*E*m i)^2) :
    ∑ i, d i^2 ≤ (a*E)^2 := by
  have h : ∑ i, (m i)^2 ≤ 1 := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) unit
    have k := (Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i)).trans unit
    nlinarith [nonneg i]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => localBound i)).trans ?_
  simp only [mul_pow (a*E), ← Finset.mul_sum]
  exact mul_le_of_le_one_right (sq_nonneg _) h

/-- Transfer the all-depth comparison to a splitting chart. The chart
    supplies the two trace identities and a bound on the common trace. -/
theorem distance_from_ranks {ι L : Type*} [DecidableEq ι] [Fintype ι] [CompleteRankLattice L]
    {P : ι → L} {h : ℕ} (h2 : 2 ≤ h)
    (ranks : ∀ S : Finset ι, S.card ≤ h → val (S.sup P) = S.card)
    {m : ι → ℝ} (mass : ∑ i, m i = 1)
    {F G : ℝ → L} (r : TreeRoot P m F) (s : TreeRoot P m G)
    (basis : α → L) (x y : α → ℝ)
    (fx : ∀ i t, basis i ≤ F t ↔ t ≤ x i) (gy : ∀ i t, basis i ≤ G t ↔ t ≤ y i)
    (tx : ∑ i, x i = 1) (ty : ∑ i, y i = 1)
    {D : ℝ} (common : 1-D ≤ ∑ i, min (x i) (y i)) :
    squareDistance x y ≤ 2 * D * min D (1 / ((h/2+1:ℕ) : ℝ)) := by
  obtain ⟨fg,gf⟩ := all_orders (independent_spans ranks) h2 r s
  rw [mass] at fg gf
  refine trace_cap x y (fun i => min (x i) (y i)) (by positivity) tx ty common
    (fun i => min_le_left _ _) (fun i => min_le_right _ _) (fun i => ?_)
  have upper := read_shift fg ((fx i (x i)).mpr le_rfl) (fun t => (gy i t).mp)
  have lower := read_shift gf ((gy i (y i)).mpr le_rfl) (fun t => (fx i t).mp)
  exact abs_le.mpr ⟨by linarith, upper⟩

end GaussianGroups
