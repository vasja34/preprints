module

public import FiniteMarks.Faces

@[expose] public section
noncomputable section
namespace FiniteMarks

open Filter Topology Set

theorem two_bounds (ω : ℝ → ℝ) {x t τ K e : ℝ}
    (mono : Monotone ω) (he : 0 ≤ e)
    (cost : ∀ s : ℝ, 0 < s → s ≤ τ → K*s ≤ e*ω s)
    (cut : 0 < τ) (pos : 0 < t)
    (linear : x ≤ K*t) (cap : x ≤ K*τ) : x ≤ e*ω t := by
  rcases le_total t τ with small|big
  · exact linear.trans (cost t pos small)
  exact cap.trans ((cost τ cut le_rfl).trans (mul_le_mul_of_nonneg_left (mono big) he))

theorem across_cells {M δ t a b j : ℝ} (ma : |a| ≤ M*δ) (mb : |b| ≤ M*δ)
    (pos : 0 ≤ M) (sep : δ ≤ 4*j^3*t) :
    |a-b| ≤ 8*M*j^3*t := by
  linarith [abs_sub a b,mul_le_mul_of_nonneg_left sep pos]

theorem modulus_limit {Y : Type*} (F : ℕ → Y → ℝ) (f : Y → ℝ) (x y : Y) {w : ℝ}
    (hx : Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hy : Tendsto (fun n => F n y) atTop (𝓝 (f y)))
    (bounds : ∀ n, |F n x-F n y| ≤ w) : |f x-f y| ≤ w :=
  le_of_tendsto (hx.sub hy).abs (Eventually.of_forall bounds)

theorem keep_separation {u v a b γ : ℝ}
    (gap : γ ≤ |a-b|) (left : |u-a| ≤ γ/4) (right : |v-b| ≤ γ/4) :
    γ/2 ≤ |u-v| := by
  have c := abs_sub_le a u b
  have h := abs_sub_le u v b
  rw [abs_sub_comm a u] at c
  linarith

theorem code_injective {Y : Type*} [MetricSpace Y] (f : Y → ℝ) (C : ℕ → Set Y)
    (δ : ℕ → ℝ) (decay : Tendsto δ atTop (𝓝 0))
    (split : ∀ n, ∀ a ∈ C n, ∀ b ∈ C n, δ n < dist a b → f a ≠ f b) :
    InjOn f {x | ∀ᶠ n in atTop, x ∈ C n} := by
  intro a ha b hb eq
  change ∀ᶠ n in atTop, a ∈ C n at ha
  change ∀ᶠ n in atTop, b ∈ C n at hb
  by_contra ne
  have near := decay.eventually (gt_mem_nhds (dist_pos.mpr ne))
  obtain ⟨n,an,bn,small⟩ := (ha.and (hb.and near)).exists
  exact split n a an b bn small eq

theorem partition_estimate {v C L t m : ℝ} (pos : 0 ≤ C)
    (h : m*t ≤ L+t) (sum : v ≤ m*(C*t)) :
    v ≤ C*(L+t) := by linarith [mul_le_mul_of_nonneg_left h pos]

theorem endpoint {v C L : ℝ} (t : ℕ → ℝ)
    (small : Tendsto t atTop (𝓝 0)) (h : ∀ n, v ≤ C*(L+t n)) :
    v ≤ C*L := by
  have lim : Tendsto (fun n => C*(L+t n)) atTop (𝓝 (C*(L+0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add small)
  simpa using ge_of_tendsto lim (Eventually.of_forall h)

theorem segment_overlap (b : ℝ → Bool) (I A B bad : Set ℝ)
    (interior : (I \ bad).Nonempty) (cover_left : I ⊆ A)
    (cover_right : I ⊆ B) (left : ∀ x ∈ A, x ∉ bad → b x = true)
    (right : ∀ x ∈ B, x ∉ bad → b x = false) : False := by
  obtain ⟨x,hx,nx⟩ := interior
  have p := left x (cover_left hx) nx
  have q := right x (cover_right hx) nx
  simp [p] at q

end FiniteMarks
