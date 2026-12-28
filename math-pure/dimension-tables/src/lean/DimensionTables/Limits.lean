module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace DimensionTables

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice Filter Topology

/-- Area removed by the extra triple node, in the normalization of energy. -/
theorem third_node (z : ℝ) :
    (1-1/2 : ℝ) * (z/3 - z^2/3) = z*(1-z)/6 := by ring

theorem penalty_nonneg {y : ℝ} (hy : 0 < y) :
    0 ≤ Real.log y + 1/y - 1 := by
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hy)
  rw [one_div,Real.log_inv] at h
  rw [one_div]; linarith

theorem correction_constant : -(1 + 1/2 + 1/3 : ℝ) + 1/6 = -5/3 := by norm_num

theorem finish_upper {R L H C v z e : ℝ} (hH : 0 < H)
    (price : L-Real.log H-5/3-e ≤ H*v)
    (energy : R ≤ L-Real.log H-1/6+z-v)
    (Lpos : 0 < L)
    (localization : (Real.log H+5/3)/H ≤ (Real.log L+5/3)/L +
      C + (Real.log (H/L)+L/H-1)) :
    R ≤ L-Real.log L-7/6 + (Real.log L+5/3)/L + C + z + e/H := by
  rw [Real.log_div hH.ne' Lpos.ne'] at localization
  have p : (L-Real.log H-5/3-e)/H ≤ v := (div_le_iff₀ hH).mpr (by linarith)
  simp only [sub_div,add_div] at p localization ⊢
  linarith

theorem quadratic_price {c B t : ℝ} (hc : 0 < c) :
    B*|t| - c*t^2 ≤ B^2/(4*c) := by
  rw [le_div_iff₀ (by positivity)]
  have h := sq_nonneg (B-2*c*|t|)
  rw [sub_sq,mul_pow _ |t|,sq_abs] at h
  nlinarith

variable {L : Type*} [Lattice L] [RealValuedLattice L]

def outside (U W : L) := val U-val (U ⊓ W)
def excess (U W : L) (s : ℝ) := s - val (W ⊔ U) + val U

theorem slack_sum (U W : L) (s : ℝ) :
    val U + s - val W = outside U W + excess U W s := by
  unfold outside excess
  rw [sup_comm]
  linarith [val_sup_add_val_inf U W]

theorem outside_decreases (U W A : L) : outside U (W ⊔ A) ≤ outside U W :=
  sub_le_sub_left (strict.monotone (inf_le_inf_left _ le_sup_left)) _

theorem excess_increases (U W A : L) (s : ℝ) :
    excess U W s ≤ excess U (W ⊔ A) (s + (val A-val (A ⊓ U))) := by
  have k := val_sup_add_val_inf A (W ⊔ U)
  rw [show A ⊔ (W ⊔ U) = W ⊔ A ⊔ U by rw [←sup_assoc,sup_comm A W]] at k
  unfold excess
  linarith [strict.monotone (inf_le_inf_left A (le_sup_right : U ≤ W ⊔ U))]

theorem one_step_slack (U W A : L) (s : ℝ) :
    let c := val A-val (A ⊓ U)
    let next := val (W ⊔ A)-val W
    max (next-c) 0 ≤ outside U W - outside U (W ⊔ A) ∧
    max (c-next) 0 ≤ excess U (W ⊔ A) (s+c) - excess U W s := by
  dsimp only
  have x := slack_sum U W s
  have y := slack_sum U (W ⊔ A) (s + (val A-val (A ⊓ U)))
  have h := outside_decreases U W A
  have k := excess_increases U W A s
  exact ⟨max_le (by linarith) (by linarith),max_le (by linarith) (by linarith)⟩

theorem backward_window (p a : ℕ → ℝ) (k l : ℕ)
    (mono : Antitone p) (ha : 0 ≤ a (k+l))
    (charge : ∀ j, p j ≤ a j - a (j+1)) :
    (l:ℝ)*p (k+l) ≤ a k := by
  have h : (∑ _ ∈ Finset.range l, p (k+l)) ≤
      ∑ i ∈ Finset.range l, (a (k+i)-a (k+(i+1))) := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    have t := Finset.mem_range.mp hi
    rw [← Nat.add_assoc]
    exact (mono (by omega : k+i ≤ k+l)).trans (charge _)
  have t := Finset.sum_range_sub' (fun i => a (k+i)) l
  rw [t, Finset.sum_const, Finset.card_range,nsmul_eq_mul,Nat.add_zero] at h
  linarith

theorem forward_window (p a : ℕ → ℝ) (k l : ℕ)
    (mono : Monotone p) (ha : 0 ≤ a k)
    (charge : ∀ j, p j ≤ a (j+1) - a j) :
    (l:ℝ)*p k ≤ a (k+l) := by
  have h : (∑ _ ∈ Finset.range l, p k) ≤
      ∑ i ∈ Finset.range l, (a (k+(i+1))-a (k+i)) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [← Nat.add_assoc]
    exact (mono (by omega : k ≤ k+i)).trans (charge _)
  have t := Finset.sum_range_sub (fun i => a (k+i)) l
  rw [t, Finset.sum_const, Finset.card_range,nsmul_eq_mul,Nat.add_zero] at h
  linarith

theorem displacement {ι : Type*} (s : Finset ι) (w z q : ι → ℝ)
    (first : ∑ i ∈ s, w i*(q i)^2 ≤ ∑ i ∈ s, w i*z i*q i) :
    ∑ i ∈ s, w i * (z i - q i)^2 ≤ (∑ i ∈ s, w i*(z i)^2) - ∑ i ∈ s, w i*(q i)^2 := by
  have e : ∑ i ∈ s, w i * (z i - q i)^2 =
      (∑ i ∈ s, w i*(z i)^2) + (∑ i ∈ s, w i*(q i)^2) -
      2*∑ i ∈ s, w i*z i*q i := by
    rw [Finset.mul_sum, ←Finset.sum_add_distrib, ←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

theorem single_gain_bound {x y c : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) :
    (x-c)^2 ≤ max (x-y) 0 + max (y-x) 0 + |y-c| := by
  have a : |x-c| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1,hc.2],by linarith [hx.2,hc.1]⟩
  have h : (x-c)^2 ≤ |x-c| := by nlinarith [sq_abs (x-c),abs_nonneg (x-c)]
  have b : |x-y| ≤ max (x-y) 0 + max (y-x) 0 :=
    abs_le.mpr ⟨by linarith [le_max_right (x-y) 0, le_max_left (y-x) 0],
      by linarith [le_max_left (x-y) 0, le_max_right (y-x) 0]⟩
  linarith [abs_sub_le x y c]

/-- Convergence of an error controlled by two telescoping windows and
    the mean deviation of the next label. -/
theorem visible_limit {e back front dev : ℕ → ℝ}
    (nonneg : ∀ n, 0 ≤ e n) (bound : ∀ n, e n ≤ back n + front n + dev n)
    (windows : ∀ t > (0:ℝ), ∀ᶠ n in atTop, back n + front n ≤ t)
    (vanishing : Tendsto dev atTop (𝓝 0)) : Tendsto e atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have h := half_pos he
  filter_upwards [windows (ε/2) h, (Metric.tendsto_nhds.mp vanishing) (ε/2) h]
    with n hw hv
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (nonneg n)]
  rw [Real.dist_eq,sub_zero] at hv
  linarith [bound n,le_abs_self (dev n)]

end DimensionTables
