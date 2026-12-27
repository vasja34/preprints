import SymplecticTomography.Frames

/-! A conditional interface to a single marked Euclidean copy.
The intersection lives in U. Specialization is applied to that one object. -/
noncomputable section
open Set Matrix

namespace SymplecticTomography

theorem Solves.pullback {X Y Q Z : Type} {read : Q → X → ℝ} {f : X → Y}
    {n : ℕ} {s : Set X} (h : Solves read f n s)
    (k : Z → X) {t : Set Z} (hk : MapsTo k t s) :
    Solves (fun q => read q ∘ k) (f ∘ k) n t := by
  induction h generalizing t with
  | done same => exact .done fun a ha b hb => same _ (hk ha) _ (hk hb)
  | ask q _ ih => exact .ask q fun a => ih a fun _ hx => ⟨hk hx.1, hx.2⟩

theorem Solves.onto {X Y Q Z : Type} (read : Q → X → ℝ) (f : X → Y)
    (k : Z → X) {n : ℕ} {s : Set X} {t : Set Z} (hk : k '' t = s) :
    Solves (fun q => read q ∘ k) (f ∘ k) n t ↔ Solves read f n s := by
  refine ⟨?_, fun h => h.pullback k (image_subset_iff.mp hk.le)⟩
  intro h
  induction h generalizing s with
  | done same =>
    subst s
    refine .done ?_
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact same _ hx _ hy
  | ask q _ ih =>
    subst s
    refine .ask q fun a => ih a ?_
    ext x
    constructor
    · rintro ⟨z, ⟨hz,ha⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,ha⟩
    · rintro ⟨⟨z,hz,rfl⟩,ha⟩
      exact ⟨z,⟨hz,ha⟩,rfl⟩

variable {ι : Type} [Fintype ι] [LinearOrder ι]

/-- W is the chosen copy inside the host. U and V are subspaces before
and after specialization at one fixed place. Zero labels use known replies. -/
structure Marking (ι W U V : Type) [Fintype ι] [LinearOrder ι] where
  embed : Label ι → W
  cut : W → ℝ → U
  meet : U → U → U
  specialize : U → V
  localRank : V → ℝ
  positive : ∀ v, localRank (specialize (cut (embed v) 1)) = tailRank (v ⬝ᵥ v)
  angular : ∀ v w, localRank (specialize (meet (cut (embed v) 0) (cut (embed w) 0))) =
    overlap v w 1

namespace Marking
variable {W U V : Type} (m : Marking ι W U V)

def reply (q : Probe (Phase ι)) (T : Frame ι) :=
  let z (v : Label ι) := m.embed (T.val *ᵥ v)
  match q with
  | .cut v => m.localRank (m.specialize (m.cut (z v) 1))
  | .meet v w => m.localRank (m.specialize (m.meet (m.cut (z v) 0) (m.cut (z w) 0)))

theorem calibration (q : Probe (Phase ι)) (T : Frame ι) :
    m.reply q T = readRank q (gram T) := by
  have hz (v : Label ι) : T.val *ᵥ v = 0 ↔ v = 0 := by
    conv_lhs => rhs; rw [← Matrix.mulVec_zero T.val]
    exact (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr
      (SymplecticGroup.symplectic_det T.property))).eq_iff
  cases q with
  | cut v => simp only [reply, readRank, m.positive, gram_energy]
  | meet v w =>
    simp only [reply, readRank, m.angular, overlap, hz, corr, lengthOf, gram_energy, gram_pair]
    simp only [energy, pair, one_mulVec]

/-- One forward and one backward simulation, for every query language. -/
theorem transfer {Q Y : Type} (label : Q → Probe (Phase ι)) (target : Form ι → Y) (n : ℕ) :
    Solves (fun q => m.reply (label q)) (target ∘ gram) n univ ↔
    Solves (fun q => readRank (label q)) target n (model ι) := by
  have h : m.reply = fun q => readRank q ∘ gram := funext fun q => funext (m.calibration q)
  rw [h]
  exact Solves.onto _ _ gram (by rw [image_univ, gram_range])

theorem fixed {Q Y : Type} (label : Q → Probe (Phase ι)) (target : Form ι → Y)
    {qs : List Q} (h : Fixed (fun q => readRank (label q)) target (model ι) qs) :
    Fixed (fun q => m.reply (label q)) (target ∘ gram) univ qs := by
  intro T _ S _ he
  apply h _ (gram_mem T) _ (gram_mem S)
  intro q hq
  simpa only [m.calibration] using he q hq

variable [Nonempty ι]

theorem cuts (n : ℕ) :
    Solves (fun q : Grid (Phase ι) => m.reply (.cut (realLabel q))) gram n univ ↔
      budget ι + 1 ≤ n :=
  (m.transfer (fun q => .cut (realLabel q)) id n).trans (single_optimal n)

theorem mixed (n : ℕ) :
    Solves m.reply gram n univ ↔ budget ι ≤ n :=
  (m.transfer id id n).trans (mixed_optimal n)

theorem original (n : ℕ) :
    Solves (fun q : Original.Query ι => m.reply (.meet (axis q.1) (axis q.2)))
        (normalized ∘ gram) n univ ↔ Fintype.card ι ^ 2 ≤ n :=
  (m.transfer (fun q : Original.Query ι => .meet (axis q.1) (axis q.2)) normalized n).trans
    (original_optimal n)

theorem sums (n : ℕ) :
    Solves (fun q : WithSums.Query (Phase ι) =>
      m.reply (.meet (WithSums.label q.1) (WithSums.label q.2))) gram n univ ↔ budget ι ≤ n :=
  (m.transfer (fun q : WithSums.Query (Phase ι) =>
    .meet (WithSums.label q.1) (WithSums.label q.2)) id n).trans (sum_optimal n)

end Marking

end SymplecticTomography
