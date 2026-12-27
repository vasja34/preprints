import NoisyTomography.Marked
import NoisyTomography.Certificate

/-! Finite noisy cuts followed by a unique fit. The proof never supplies the decoder
with the unknown scale or the columns' Gram matrix. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

open SymplecticTomography.Shtuka
variable {ι μ : Type} [Fintype ι] [LinearOrder ι] [Fintype μ]
  {V : μ → Label ι} {X Y Z G : Form ι} {y z : Vec μ} {l γ : ℝ}

variable {f ε r x : ℝ} {w : Datum ι}

theorem relative_size (hf : 1 < f) (hz : ∀ i, 0 ≤ z i)
    (cover : ∀ i, Covers f (y i) (z i)) : size (y-z) ≤ (f-1)*size z := by
  have hp : 0 < f := by linarith
  have p (i : μ) : |y i - z i| ≤ (f-1)*z i := by
    obtain ⟨a,b⟩ := cover i
    have yn : 0 ≤ y i := nonneg_of_mul_nonneg_right ((hz i).trans a) hp
    rw [abs_le]
    constructor
    · by_cases h : y i ≤ z i
      · nlinarith [mul_nonneg (sub_nonneg.mpr hf.le) (sub_nonneg.mpr h)]
      · nlinarith [hz i]
    · linarith
  have a : normSq (y-z) ≤ (f-1)^2 * normSq z := by
    rw [normSq,normSq,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.sub_apply,← mul_pow,← sq_abs (y i-z i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (p i) _
  apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr hf.le) (size_nn z))
  rwa [mul_pow,size_sq,size_sq]

theorem calibrated_gain (hw : w ∈ inputs omegaObject ι) (hf : 1 < f)
    (h : Sharp V γ) (hl : γ ≤ l) (cover : ∀ i, Covers f (y i) (values V (target omegaObject w) i))
    (hx : Fits V l y X) :
    size (values V X - values V (target omegaObject w)) ≤
      (2*l/(2*l-γ)) * ((f-1)*size (values V (target omegaObject w))) := by
  have hg := actual_model hw
  exact (hx.pure_gains hg h hl).1.trans
    (mul_le_mul_of_nonneg_left (relative_size hf (fun i => pair_nonneg hg.1 _) cover)
      (div_nonneg (by linarith [h.pos]) (by linarith [h.pos])))

def estimate (f r : ℝ) (k : μ → ℤ) : Vec μ := fun i => f * pitch f r ^ k i

theorem reconstruct (p : Nat.Primes) (hf : 1 < f) (he : 2*ε < contrast f)
    (h : Sharp V γ) (hl : γ ≤ l) (hv : ∀ i, V i ≠ 0) :
    ∃ r x : ℝ, 1 < r ∧ r < f ∧ 0 < x ∧ 2*ε < shift r x ∧
    ∀ w ∈ inputs omegaObject ι, ∀ b : μ → ℤ → ℝ,
    (∀ i k, |b i k - cutRead w (scales p (V i) f r x k)| ≤ ε) →
    (∃ k : μ → ℤ, ∀ i, Crossing ε r x (b i) (k i)) ∧
    ∀ k : μ → ℤ, (∀ i, Crossing ε r x (b i) (k i)) →
    let d := estimate f r k
    (∀ i, Covers f (d i) (values V (target omegaObject w) i)) ∧
    (∃! X, Fits V l d X) ∧
    ∀ X, Fits V l d X → size (values V X - values V (target omegaObject w)) ≤
      (2*l/(2*l-γ)) * ((f-1)*size (values V (target omegaObject w))) := by
  obtain ⟨r,x,hr,rf,hx,g⟩ := choose_inner hf he
  refine ⟨r,x,hr,rf,hx,g,?_⟩
  intro w hw b ok
  constructor
  · exact Classical.axiomOfChoice fun i =>
      let h := finite_calibration hw p (hv i) hr rf hx g (ok i)
      h.imp fun _ hk => hk.1
  intro k cross
  have u (i : μ) : Covers f (estimate f r k i) (values V (target omegaObject w) i) := by
    have pc := calibrate hr rf hx g (pair_pos (actual_model hw).1 (hv i))
      (actual_band hw p _ hr rf (ok i)) (cross i)
    exact ⟨pc.1.le,pc.2.le⟩
  exact ⟨u,well_posed h hl _,fun _ hy => calibrated_gain hw hf h hl u hy⟩

end NoisyTomography
