import SymplecticTomography.FiltrationRanks
import SymplecticTomography.Scope

/-! The device takes a family of filtrations as input. The matrix T occurs
only in the promise and the proof. A query is evaluated by the same
operations on every admissible input. -/
noncomputable section
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open Matrix Set
namespace SymplecticTomography.Shtuka
open Quadrant

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
    {ι : Type} [Fintype ι] [LinearOrder ι]

abbrev Columns (A : ArithmeticGaussianGeometry) (ι : Type) := Phase ι → A.M.F

def hide (T : Frame ι) : Columns A ι := (chart A (Phase ι)).columns T.val

def inputs (A : ArithmeticGaussianGeometry) (ι : Type) [Fintype ι] [LinearOrder ι] :=
  Set.range (hide A (ι := ι))

def target (z : Columns A ι) : Form ι := SignedAxes.table z

theorem target_hide (T : Frame ι) : target A (hide A T) = gram T :=
  (chart A (Phase ι)).table_columns T.val

theorem image : target A '' inputs A ι = model ι := by
  rw [inputs, ← Set.range_comp, show target A ∘ hide A (ι := ι) = gram from funext (target_hide A),
    gram_range]

def build (z : Columns A ι) (v : Label ι) := (chart A (Phase ι)).name z v

theorem build_hide (T : Frame ι) (v : Label ι) :
    build A (hide A T) v = (chart A (Phase ι)).point (T.val *ᵥ v) :=
  (chart A (Phase ι)).name_columns T.val v

theorem build_marked {z : Columns A ι} (hz : z ∈ inputs A ι) (v : Label ι) :
    MarkedPaths.Marked A.toGaussianGeometry (build A z v) := by
  obtain ⟨T, rfl⟩ := hz
  rw [build_hide]
  exact marked A _

theorem build_axis {z : Columns A ι} (hz : z ∈ inputs A ι) (i : Phase ι) :
    build A z (axis i) = z i := by
  obtain ⟨T,rfl⟩ := hz
  rw [build_hide, axis, Matrix.mulVec_single_one]
  rfl

theorem build_sum {z : Columns A ι} (hz : z ∈ inputs A ι) (v w : Label ι) :
    build A z (v + w) = build A z v ⊞₂ build A z w := by
  obtain ⟨T,rfl⟩ := hz
  rw [build_hide, build_hide, build_hide, Matrix.mulVec_add, SignedAxes.point_add]

/-- A single first-layer readout, also for a meet. -/
def observe (q : Probe (Phase ι)) (z : Columns A ι) : ℝ :=
  match q with
  | .cut v => layer A p ((build A z v).step 1)
  | .meet v w => layer A p ((build A z v).step 0 ⊓ (build A z w).step 0)

theorem on_frame (q : Probe (Phase ι)) (T : Frame ι) :
    observe A p q (hide A T) = (marking A p ι).reply q T := by
  cases q <;> simp only [observe, build_hide] <;> rfl

theorem evaluate (q : Probe (Phase ι)) {z : Columns A ι} (hz : z ∈ inputs A ι) :
    observe A p q z = readRank q (target A z) := by
  obtain ⟨T,rfl⟩ := hz
  rw [on_frame, target_hide, Marking.calibration]

theorem prime_independent (q : Nat.Primes) (test : Probe (Phase ι)) {z : Columns A ι}
    (hz : z ∈ inputs A ι) : observe A p test z = observe A q test z :=
  (evaluate A p test hz).trans (evaluate A q test hz).symm

theorem at_any_prime {Q Y : Type} (label : Q → Probe (Phase ι)) (f : Form ι → Y) (n : ℕ) :
    Solves (fun q : Nat.Primes × Q => observe A q.1 (label q.2)) (f ∘ target A) n (inputs A ι) ↔
      Solves (fun q => observe A p (label q)) (f ∘ target A) n (inputs A ι) := by
  constructor
  · intro h
    apply h.simulate
    rintro ⟨t,q⟩
    refine ⟨q, fun x hx y hy e => ?_⟩
    exact (prime_independent A t p _ hx).trans (e.trans (prime_independent A t p _ hy).symm)
  · intro h
    exact h.simulate fun q => ⟨(p,q), fun _ _ _ _ e => e⟩

theorem zero_cut {z : Columns A ι} (hz : z ∈ inputs A ι) (i : Phase ι) :
    layer A p ((z i).step 0) = 1/2 := by
  have e := evaluate A p (.meet (axis i) (axis i)) hz
  rw [observe, build_axis A hz, inf_idem] at e
  have hg : target A z ∈ model ι := by
    rw [← image A]
    exact Set.mem_image_of_mem _ hz
  have hpos : 0 < target A z i i := by
    simpa only [energy_axis] using (show 0 < energy (axis i) (target A z) from pair_pos hg.1 (axis_ne i))
  refine e.trans ?_
  change axisMeet i i (target A z) = _
  rw [Mixed.axis_sector, axis_corr, Real.mul_self_sqrt hpos.le, div_self hpos.ne',
    sector, Real.arccos_one, sub_zero]
  have hp := Real.pi_pos
  field_simp

/-- With arbitrary thresholds the same one-readout simulation still works. -/
def thresholds (q : Request (Phase ι)) (z : Columns A ι) :=
  layer A p ((build A z q.x).step q.a ⊓ (build A z q.y).step q.b)

theorem threshold_frame (q : Request (Phase ι)) (T : Frame ι) :
    thresholds A p q (hide A T) = query q (gram T) := by
  rw [thresholds, build_hide, build_hide, joint_rank]
  exact Ambient.frame_mass T q.x q.y q.a q.b

theorem transfer {Q Y : Type} (label : Q → Probe (Phase ι)) (f : Form ι → Y) (n : ℕ) :
    Solves (fun q => observe A p (label q)) (f ∘ target A) n (inputs A ι) ↔
      Solves (fun q => readRank (label q)) f n (model ι) := by
  have onto : hide A '' (Set.univ : Set (Frame ι)) = inputs A ι := Set.image_univ
  rw [← Solves.onto _ _ _ onto]
  have hr : (fun q => observe A p (label q) ∘ hide A) =
      fun q => (marking A p ι).reply (label q) :=
    funext fun q => funext (on_frame A p (label q))
  have ht : (f ∘ target A) ∘ hide A = f ∘ gram :=
    funext fun T => congrArg f (target_hide A T)
  rw [hr, ht, Marking.transfer]

theorem fixed_iff {Q Y : Type} (label : Q → Probe (Phase ι)) (f : Form ι → Y) (qs : List Q) :
    Fixed (fun q => observe A p (label q)) (f ∘ target A) (inputs A ι) qs ↔
      Fixed (fun q => readRank (label q)) f (model ι) qs := by
  constructor
  · intro h G hg H hh e
    rw [← image A] at hg hh
    obtain ⟨x,hx,rfl⟩ := hg
    obtain ⟨y,hy,rfl⟩ := hh
    exact h _ hx _ hy fun q hq =>
      (evaluate A p (label q) hx).trans ((e q hq).trans (evaluate A p (label q) hy).symm)
  · intro h x hx y hy e
    have mem {v} (hv : v ∈ inputs A ι) : target A v ∈ model ι :=
      by rw [← image A]; exact Set.mem_image_of_mem (target A) hv
    exact h _ (mem hx) _ (mem hy) fun q hq =>
      (evaluate A p (label q) hx).symm.trans ((e q hq).trans (evaluate A p (label q) hy))

theorem threshold_transfer (n : ℕ) :
    Solves (thresholds A p (ι := ι)) (target A) n (inputs A ι) ↔
      Solves query id n (model ι) := by
  have onto : hide A '' (Set.univ : Set (Frame ι)) = inputs A ι := Set.image_univ
  rw [← Solves.onto _ _ _ onto]
  have hr : (fun q => thresholds A p q ∘ hide A (ι := ι)) = fun q => query q ∘ gram :=
    funext fun q => funext (threshold_frame A p q)
  rw [hr, show target A ∘ hide A (ι := ι) = gram from funext (target_hide A)]
  exact Solves.onto query id gram (by rw [Set.image_univ, gram_range])

end SymplecticTomography.Shtuka
