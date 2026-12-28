module

public import HiddenRuns.Chart

@[expose] public section
noncomputable section
namespace HiddenRuns


variable {ι : Type*} [Fintype ι]

def deficit (x h : ℝ) := max (h-x) 0

def water (v : ι → ℝ) (h : ℝ) : Prop :=
  ∑ i, min (v i) h = ((Fintype.card ι : ℝ)-1)*h

def delta (v : ι → ℝ) (h : ℝ) : ℝ := ∑ i, v i * deficit (v i) h

theorem water_equivalence (v : ι → ℝ) (h : ℝ) :
    water v h ↔ ∑ i, deficit (v i) h = h := by
  have e : ∑ i, deficit (v i) h = ∑ i, (h-min (v i) h) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold deficit
    rcases le_total (v i) h with u|u
    · rw [min_eq_left u, max_eq_left (sub_nonneg.mpr u)]
    rw [min_eq_right u,sub_self,max_eq_right (sub_nonpos.mpr u)]
  unfold water
  rw [e, Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  constructor <;> intro p <;> linarith

theorem omission (v : ι → ℝ) (h : ℝ) (w : water v h) (i : ι) :
    v i = (∑ j, deficit (v j) h) - deficit (v i) h + max (v i - h) 0 := by
  rw [(water_equivalence v h).mp w]
  unfold deficit
  rcases le_total (v i) h with u|u
  · rw [max_eq_left (sub_nonneg.mpr u),max_eq_right (sub_nonpos.mpr u)]
    ring
  rw [max_eq_right (sub_nonpos.mpr u),max_eq_left (sub_nonneg.mpr u)]
  ring

theorem level_lower {v : ι → ℝ} {h m : ℝ}
    (w : water v h) (u : ∀ i, m ≤ v i) (mh : m ≤ h) :
    (Fintype.card ι:ℝ)*m ≤ ((Fintype.card ι:ℝ)-1)*h := by
  change ∑ i, min (v i) h = _ at w
  rw [← w]
  have z : (∑ _i : ι, m) ≤ ∑ i, min (v i) h :=
    Finset.sum_le_sum fun i _ => le_min (u i) mh
  simpa using z

theorem level_upper {v : ι → ℝ} {h M : ℝ}
    (w : water v h) (u : ∀ i, v i ≤ M) :
    ((Fintype.card ι:ℝ)-1)*h ≤ (Fintype.card ι:ℝ)*M := by
  change ∑ i, min (v i) h = _ at w
  rw [← w]
  have z : (∑ i, min (v i) h) ≤ ∑ _i : ι, M :=
    Finset.sum_le_sum fun i _ => (min_le_left _ _).trans (u i)
  simpa using z

theorem positive_level {v : ι → ℝ} {h m : ℝ} (w : water v h) (a : 0 < h)
    (u : ∀ i, m ≤ v i) : m ≤ h := by
  by_contra! k
  have n : ∀ i, deficit (v i) h = 0 := by
    intro i
    exact max_eq_right (sub_nonpos.mpr (k.le.trans (u i)))
  have p := (water_equivalence v h).mp w
  simp [n] at p
  linarith

theorem local_bounds {v : ι → ℝ} {h m M : ℝ} (w : water v h)
    (lo : ∀ i, m ≤ v i) (hi : ∀ i, v i ≤ M) :
    m*h ≤ delta v h ∧ delta v h ≤ M*h := by
  have comp : ∀ x, x*h = ∑ i, x * deficit (v i) h := by
    intro x
    rw [← Finset.mul_sum,(water_equivalence v h).mp w]
  unfold delta
  rw [comp m,comp M]
  exact ⟨Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (lo i) (le_max_right _ _)),
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hi i) (le_max_right _ _))⟩

theorem local_correction {v : ι → ℝ} {h m M : ℝ} (w : water v h)
    (n : 1 < (Fintype.card ι:ℝ)) (a : 0 < h) (p : 0 ≤ m) (q : 0 ≤ M)
    (lo : ∀ i, m ≤ v i) (hi : ∀ i, v i ≤ M) :
    (Fintype.card ι:ℝ)/((Fintype.card ι:ℝ)-1)*m^2 ≤ delta v h ∧
    delta v h ≤ (Fintype.card ι:ℝ)/((Fintype.card ι:ℝ)-1)*M^2 := by
  have d := sub_pos.mpr n
  obtain ⟨l,u⟩ := local_bounds w lo hi
  have low := level_lower w lo (positive_level w a lo)
  have high := level_upper w hi
  constructor
  · apply le_trans _ l
    rw [div_mul_eq_mul_div, div_le_iff₀ d]
    nlinarith [mul_le_mul_of_nonneg_right low p]
  apply le_trans u
  rw [div_mul_eq_mul_div, le_div_iff₀ d]
  nlinarith [mul_le_mul_of_nonneg_right high q]

omit [Fintype ι] in
theorem light_square (v : ι → ℝ) (A : Finset ι) (h : ℝ)
    (sum_light : ∑ i ∈ A, v i = ((A.card:ℝ)-1)*h) :
    ∑ i ∈ A, v i * (h-v i) = ((A.card:ℝ)-1)*h^2-∑ i ∈ A, (v i)^2 := by
  simp_rw [mul_sub,← sq]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,sum_light]
  ring

end HiddenRuns
