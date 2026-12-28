module

public import Survival.Quotients
public import Survival.Totals

@[expose] public section
noncomputable section
namespace Survival

def clip (a y : ℝ) : ℝ := min a (max 0 y)

def estimate (m c d j b : ℝ) : ℝ :=
  if j/2 ≤ b then (m-d)/2 else clip (m-d) (m-c)

theorem envelope {m e d : ℝ} (h : e ≤ m) (k : d ≤ e) :
    0 ≤ m-e ∧ m-e ≤ m-d := ⟨by linarith,by linarith⟩

theorem clipping {a x : ℝ} (l : 0 ≤ x) (r : x ≤ a) (y : ℝ) :
    |x-clip a y| ≤ |x-y| := by
  unfold clip
  by_cases h : y ≤ 0
  · rw [max_eq_left h,min_eq_right (l.trans r),sub_zero,abs_of_nonneg l,
        abs_of_nonneg (by linarith : 0 ≤ x-y)]
    linarith
  rw [max_eq_right (le_of_not_ge h)]
  by_cases o : a ≤ y
  · rw [min_eq_left o,abs_of_nonpos (by linarith : x-a ≤ 0),
        abs_of_nonpos (by linarith : x-y ≤ 0)]
    linarith
  rw [min_eq_right (le_of_not_ge o)]

theorem point_half {m e d : ℝ} (h : e ≤ m) (k : d ≤ e) :
    |m-e-(m-d)/2| ≤ (m-d)/2 := by
  simpa using centre_bound (envelope h k).1 (envelope h k).2

theorem via_middle {m e d c v : ℝ} (h : e ≤ m) (k : d ≤ e)
    (he : v ≤ e) (hc : v ≤ c) :
    |m-e-clip (m-d) (m-c)| ≤ (e-v)+(c-v) := by
  refine (clipping (envelope h k).1 (envelope h k).2 (m-c)).trans ?_
  rw [abs_le]
  constructor <;> linarith

theorem compete {j b c d q : ℝ} (mass : j+b = d) (cost : d+c ≤ q) :
    min (j/2) (c+b) ≤ q/3 := by
  linarith [min_le_left (j/2) (c+b),min_le_right (j/2) (c+b)]

theorem layer_sum {m e : ℕ → ℝ} {D E : ℝ} (hm : HasSum m D) (he : HasSum e E) :
    HasSum (fun k => m k-e k) (D-E) := hm.sub he

theorem dominated_error {a r : ℕ → ℝ} {A : ℝ}
    (ha : HasSum a A) (le : ∀ k, |r k| ≤ a k) :
    Summable (fun k => |r k|) ∧ (∑' k, |r k|) ≤ A := by
  have s := Summable.of_nonneg_of_le (fun k => abs_nonneg (r k)) le ha.summable
  exact ⟨s, (s.tsum_le_tsum le ha.summable).trans_eq ha.tsum_eq⟩

/-- Local error for all depths. Inputs are the four summable layer laws and
    their common lower profile, with the rank identities from the image diagram. -/
theorem profile_third {m e c d v : ℕ → ℝ} {M E C D V j b q : ℝ}
    (hm : HasSum m M) (he : HasSum e E) (hc : HasSum c C)
    (hd : HasSum d D) (hv : HasSum v V)
    (below : ∀ k, e k ≤ m k) (onTop : ∀ k, d k ≤ e k)
    (left : ∀ k, v k ≤ e k) (right : ∀ k, v k ≤ c k)
    (host : M-D = j) (exact : E-V = D)
    (lost : C-V ≤ b) (charge : j+b+D ≤ q) :
    let err := fun k => |m k-e k-estimate (m k) (c k) (d k) j (D+b)|
    Summable err ∧ (∑' k, err k) ≤ q/3 := by
  have bound : min (j/2) (D+b) ≤ q/3 := compete rfl charge
  dsimp only
  by_cases h : j/2 ≤ D+b
  · rw [min_eq_left h] at bound
    have dom := dominated_error ((hm.sub hd).div_const 2)
      (r := fun k => m k-e k-estimate (m k) (c k) (d k) j (D+b))
      (fun k => by
        simp only [estimate, ite_eq_left h]
        exact point_half (below k) (onTop k))
    exact ⟨dom.1,dom.2.trans (by linarith)⟩
  · rw [min_eq_right (le_of_not_ge h)] at bound
    have dom := dominated_error ((he.sub hv).add (hc.sub hv))
      (r := fun k => m k-e k-estimate (m k) (c k) (d k) j (D+b))
      (fun k => by
        simp only [estimate, ite_eq_right h]
        exact via_middle (below k) (onTop k) (left k) (right k))
    exact ⟨dom.1,dom.2.trans (by linarith)⟩

theorem exact_second {m e : ℝ} (h : 0 ≤ m-e) (j : ℝ) (hj : 0 < j) (he : 0 ≤ e) :
    estimate m e 0 j 0 = m-e := by
  unfold estimate clip
  rw [ite_eq_right (by linarith : ¬ j/2 ≤ 0),max_eq_right h,
    min_eq_right (by linarith)]


end Survival
