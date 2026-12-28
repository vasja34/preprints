module

public import HiddenBoxes.Noise

@[expose] public section
noncomputable section
namespace HiddenBoxes


open Filter Topology

/-- Windows and logarithmic fit errors at a positive inverse range w.
The supplied inequalities allow an arbitrary fixed shrinkage and expansion.
Their derivation from the heat kernel is in the article. -/
structure Bounds {ι : Type*} (l : Filter ι) (w T logError : ι → ℝ) (R P : ℝ) : Prop where
  shrinks : Tendsto w l (𝓝 0)
  positive : ∀ᶠ i in l, 0 < w i
  sandwich : ∀ d : ℝ, 0 < d → d < 1 → ∃ K : ℝ, ∀ᶠ i in l,
    (R-d)/w i ≤ T i ∧ T i ≤ (R+d)/w i ∧
    (-P-d)/(w i)^2-K ≤ logError i ∧ logError i ≤ (-P+d)/(w i)^2+K

theorem scaled {ι : Type*} {l : Filter ι} {w T ell : ι → ℝ} {R P : ℝ}
    (h : Bounds l w T ell R P) :
    Tendsto (fun i => w i*T i) l (𝓝 R) ∧
    Tendsto (fun i => (w i)^2*ell i) l (𝓝 (-P)) := by
  have both (ε : ℝ) (p : 0 < ε) : ∀ᶠ i in l,
      dist (w i*T i) R < ε ∧ dist ((w i)^2*ell i) (-P) < ε := by
    let d := min (ε/3) (1/2)
    have dp : 0 < d := lt_min (by linarith) (by norm_num)
    have de : d ≤ ε/3 := min_le_left _ _
    have ds : d < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨K,ineq⟩ := h.sandwich d dp ds
    have hl : Tendsto (fun i => K*(w i)^2) l (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K) (f := l)).mul (h.shrinks.pow 2)
    filter_upwards [h.positive,ineq,hl.eventually (gt_mem_nhds dp)]
      with i pos abcd small
    obtain ⟨a,b,c,g⟩ := abcd
    rw [div_le_iff₀ pos] at a
    rw [le_div_iff₀ pos] at b
    have pq := pow_pos pos 2
    have u := (div_le_iff₀ pq).mp (sub_le_iff_le_add.mp c)
    have v := (le_div_iff₀ pq).mp (sub_le_iff_le_add.mpr g)
    change K*(w i)^2 < d at small
    rw [Real.dist_eq,Real.dist_eq,abs_lt,abs_lt]
    constructor <;> constructor <;> linarith
  constructor
  · exact Metric.tendsto_nhds.mpr (fun ε p => (both ε p).mono (fun _ a => a.1))
  exact Metric.tendsto_nhds.mpr (fun ε p => (both ε p).mono (fun _ a => a.2))

theorem finite_prices {ι : Type*} {l : Filter ι} {w T ell : ι → ℝ} {R M : ℝ}
    (h : Bounds l w T ell R (M^2/2)) :
    Tendsto (fun i => w i*T i) l (𝓝 R) ∧
    Tendsto (fun i => (w i)^2*ell i) l (𝓝 (-(M^2/2))) := scaled h

theorem escape_prices {ι : Type*} {l : Filter ι} {w T ell : ι → ℝ}
    (h : Bounds l w T ell 1 (3/2)) :
    Tendsto (fun i => w i*T i) l (𝓝 1) ∧
    Tendsto (fun i => (w i)^2*ell i) l (𝓝 (-(3/2))) := scaled h

end HiddenBoxes
