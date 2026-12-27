import NoisyTomography.RationalAnswers
import NoisyTomography.Design
import NoisyTomography.Gains
import SymplecticTomography.ShtukaExperiment
import AbsoluteShtuka.Results.Construction

/-! The actual first-layer cut experiment on the constructed object. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

open ArithmeticProofFramework SymplecticTomography.Shtuka

abbrev omegaObject := AbsoluteShtuka.witness
abbrev Datum (ι : Type) := Columns omegaObject ι
abbrev Question (ι : Type) := Nat.Primes × Label ι

variable {ι : Type} [Fintype ι] [LinearOrder ι] {z : Datum ι} {r x a f ε s : ℝ}

def cutRead (z : Datum ι) (q : Question ι) :=
  observe omegaObject q.1 (.cut q.2) z

theorem actual_model (hz : z ∈ inputs omegaObject ι) : target omegaObject z ∈ model ι := by
  rw [← Shtuka.image omegaObject]
  exact mem_image_of_mem _ hz

theorem read_cut (hz : z ∈ inputs omegaObject ι) (q : Question ι) :
    cutRead z q = tailRank (energy q.2 (target omegaObject z)) := by
  rw [cutRead,evaluate _ _ _ hz]
  rfl

theorem exact_cut (hz : z ∈ inputs omegaObject ι) (q : Question ι) :
    decodeTail (cutRead z q) = energy q.2 (target omegaObject z) := by
  rw [read_cut hz]
  exact tail_left (pair_nonneg (actual_model hz).1 _)

def scales (p : Nat.Primes) (v : Label ι) (f r x : ℝ) (k : ℤ) : Question ι :=
  (p,scaleAt r x (pitch f r ^ k) • v)

theorem read_scaled (hz : z ∈ inputs omegaObject ι) (p : Nat.Primes) (v : Label ι)
    (ha : 0 < a) :
    cutRead z (p,scaleAt r x a • v) =
      tailRank (energyAt r x a (energy v (target omegaObject z))) := by
  rw [read_cut hz,← energy_scale ha]
  simp only [energy,pair_smul_l,pair_smul_r,mul_assoc,sq]

def firstAxis : Arrow := axis (.inl 0)

def firstValue (z : Datum OneMode) := energy firstAxis (target omegaObject z)

theorem actual_squeeze (hs : 0 < s) :
    ∃ z ∈ inputs omegaObject OneMode, firstValue z = s ∧
      ∀ q : Question OneMode, cutRead z q = reading s q.2 := by
  have hm := squeezed_model hs
  rw [← Shtuka.image omegaObject] at hm
  obtain ⟨z,hz,eq⟩ := hm
  refine ⟨z,hz,by rw [firstValue,firstAxis,eq,first_energy hs],fun q => ?_⟩
  rw [read_cut hz,eq]
  rfl

/-- A finite certificate for each true input and permitted reply function.
The finite set and the estimate must work for all compatible inputs. -/
def Certifies {α : Type} (f ε : ℝ) (ask : α → Question OneMode) :=
  ∀ z ∈ inputs omegaObject OneMode, ∀ b : α → ℝ, (∀ i, |b i-cutRead z (ask i)| ≤ ε) →
    ∃ (J : Finset α) (g : ℝ), ∀ u ∈ inputs omegaObject OneMode,
      (∀ i ∈ J, |b i-cutRead u (ask i)| ≤ ε) → Covers f g (firstValue u)

theorem no_certificate {α : Type} [Countable α] (hf : 1 < f) (he : contrast f ≤ 2*ε)
    (ask : α → Question OneMode) : ¬ Certifies f ε ask := by
  obtain ⟨s,hs,b,hb,perturb⟩ := finite_obstruction hf he (fun i => (ask i).2)
  obtain ⟨z,hz,ez,rz⟩ := actual_squeeze hs
  have ok (i : α) : |(b i:ℝ)-cutRead z (ask i)| ≤ ε := by rw [rz]; exact (hb i).le
  intro cert
  obtain ⟨J,g,good⟩ := cert z hz (fun i => b i) ok
  have x := good z hz (fun i _ => ok i)
  rw [ez] at x
  obtain ⟨t,ht,pt⟩ := perturb J
  have hp : 0 < f := by linarith
  obtain ⟨u,hu,eu,ru⟩ := actual_squeeze ((show 0 < f^2*s by positivity).trans ht)
  have y := good u hu (fun i hi => by rw [ru]; exact (pt i hi).le)
  rw [eu] at y
  exact incompatible hf ht x y


theorem actual_band (hz : z ∈ inputs omegaObject ι) (p : Nat.Primes) (v : Label ι)
    {b : ℤ → ℝ} (hr : 1 < r) (hf : r < f)
    (ok : ∀ k, |b k-cutRead z (scales p v f r x k)| ≤ ε) :
    Band ε f r x (energy v (target omegaObject z)) b := by
  have pq : 0 < pitch f r := lt_trans zero_lt_one (pitch_gt hr hf)
  intro k
  simpa only [scales,read_scaled hz _ _ (zpow_pos pq k),GoodRank] using ok k

theorem finite_calibration (hz : z ∈ inputs omegaObject ι) (p : Nat.Primes)
    {v : Label ι} (hv : v ≠ 0) {b : ℤ → ℝ}
    (hr : 1 < r) (hf : r < f) (hx : 0 < x) (h : 2*ε < shift r x)
    (ok : ∀ k, |b k-cutRead z (scales p v f r x k)| ≤ ε) :
    ∃ k : ℤ, Crossing ε r x b k ∧ ∀ u ∈ inputs omegaObject ι,
      (∀ i ∈ ({k,k+1} : Finset ℤ), |b i-cutRead u (scales p v f r x i)| ≤ ε) →
      Covers f (f*pitch f r^k) (energy v (target omegaObject u)) := by
  have pz : 0 < energy v (target omegaObject z) := pair_pos (actual_model hz).1 hv
  obtain ⟨N,a,d⟩ := scales_end (r := r) (pitch_gt hr hf) pz
  obtain ⟨k,_,_,hk⟩ := search_stops hr hf hx h pz (actual_band hz p v hr hf ok) a d
  refine ⟨k,hk,fun u hu valid => ?_⟩
  let b' := fun i => if i ∈ ({k,k+1} : Finset ℤ) then b i else cutRead u (scales p v f r x i)
  have he := le_trans (abs_nonneg _) (ok 0)
  have v' (i : ℤ) : |b' i-cutRead u (scales p v f r x i)| ≤ ε := by
    dsimp [b']
    split
    · exact valid _ ‹_›
    · simpa using he
  have hc : Crossing ε r x b' k := by simpa [Crossing,b'] using hk
  have pu : 0 < energy v (target omegaObject u) := pair_pos (actual_model hu).1 hv
  have c := calibrate hr hf hx h pu (actual_band hu p v hr hf v') hc
  exact ⟨c.1.le,c.2.le⟩

theorem first_threshold (p : Nat.Primes) (hf : 1 < f) :
    (∃ ask : ℤ → Question OneMode, Certifies f ε ask) ↔ 2*ε < contrast f := by
  constructor
  · rintro ⟨ask,h⟩
    exact lt_of_not_ge fun bad => no_certificate hf bad ask h
  · intro h
    obtain ⟨r,x,hr,hf',hx,gap⟩ := choose_inner hf h
    refine ⟨scales p firstAxis f r x,fun z hz b ok => ?_⟩
    obtain ⟨k,_,g⟩ := finite_calibration hz p (v := firstAxis) (axis_ne _) hr hf' hx gap ok
    exact ⟨{k,k+1},_,g⟩

theorem same_object (hf : 1 < f) :
    AbsoluteShtuka.Laws.Arithmetic (AbsoluteShtuka.Laws.forget omegaObject) ∧
    AbsoluteShtuka.ImageRanks omegaObject ∧
    ((∃ ask : ℤ → Question OneMode, Certifies f ε ask) ↔ 2*ε < contrast f) :=
  ⟨AbsoluteShtuka.arithmetic,AbsoluteShtuka.image_ranks,
    first_threshold ⟨2,Nat.prime_two⟩ hf⟩

end NoisyTomography
