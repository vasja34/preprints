import SymplecticTomography.Image
import SymplecticTomography.Calibration

/-! Exact calibrated queries, their analytic representatives and the fixed mixed design. -/
noncomputable section
open Matrix Set
open scoped Matrix.Norms.Operator

namespace SymplecticTomography

inductive Probe (α : Type)
  | cut (v : Vec α)
  | meet (v w : Vec α)

variable {α : Type} [Fintype α]

instance probeNonempty : Nonempty (Probe α) := ⟨.cut 0⟩

def readRank : Probe α → Sq α → ℝ
  | .cut v => fun G => tailRank (energy v G)
  | .meet v w => overlap v w

def proxy : Probe α → Sq α → ℝ
  | .cut v => energy v
  | .meet v w => corr v w

def singleRank (v : Grid α) := fun G => tailRank (integerEnergy v G)

theorem proxy_analytic (q : Probe α) {G : Sq α} (hG : G.PosDef) :
    AnalyticAt ℝ (proxy q) G := by
  cases q with
  | cut v => exact analytic_energy _ _
  | meet v w => exact corr_analytic hG _ _

theorem rank_of_proxy (q : Probe α) {G H : Sq α} (he : proxy q G = proxy q H) :
    readRank q G = readRank q H := by
  cases q with
  | cut v => exact congrArg tailRank he
  | meet v w =>
    change corr v w G = corr v w H at he
    simp only [readRank, overlap, he]

variable {ι : Type} [Fintype ι] [LinearOrder ι] {G H : Form ι}
  {n : ℕ}

theorem single_optimal [Nonempty ι] (n : ℕ) :
    Solves (singleRank (α := Phase ι)) id n (model ι) ↔ budget ι + 1 ≤ n := by
  rw [← energy_optimal]
  constructor
  · intro h
    exact h.simulate fun q => ⟨q, fun _ _ _ _ he => congrArg tailRank he⟩
  · intro h
    exact h.simulate fun q => ⟨q, fun _ hx _ hy he =>
      (tail_inj (pair_nonneg hx.1 _) (pair_nonneg hy.1 _)).mp he⟩

theorem rank_lower [Nonempty ι] (h : Solves (readRank (α := Phase ι)) id n (model ι)) :
    budget ι ≤ n := by
  by_contra! hlt
  apply analytic_lower (read := proxy) (ι := ι) (fun q _ hg => proxy_analytic q hg.1)
  exact (h.extend (show n ≤ budget ι - 1 by omega)).simulate
    (fun q => ⟨q, fun _ _ _ _ he => rank_of_proxy q he⟩)

def lengthMatch (G H : Form ι) := ∀ i : ι, G (.inl i) (.inl i) = H (.inl i) (.inl i)

abbrev axisMeet [DecidableEq α] (a b : α) (G : Sq α) :=
  overlap (axis a) (axis b) G

def angleMatch (G H : Form ι) :=
  (∀ i j : ι, i < j → axisMeet (.inl i) (.inl j) G = axisMeet (.inl i) (.inl j) H) ∧
  (∀ i j : ι, i ≤ j → axisMeet (.inl i) (.inr j) G = axisMeet (.inl i) (.inr j) H)

theorem code_corr (hg : G ∈ model ι) (i j : ι) :
    columnCode G j i = Real.sqrt (G (.inl i) (.inl i)) *
      corr (axis (.inl i)) (axis (.inr j)) G := by
  rw [columnCode, axis_corr]
  have hp : Real.sqrt (G (.inl i) (.inl i)) ≠ 0 := (Real.sqrt_pos.mpr hg.1.diag_pos).ne'
  field_simp

theorem mixed_unique (hg : G ∈ model ι) (hh : H ∈ model ι)
    (hl : lengthMatch G H) (hm : angleMatch G H) : G = H := by
  apply code_unique hg hh
  · apply upper_ext (symmetric (leading_pos hg)) (symmetric (leading_pos hh))
    intro i j hij
    rcases hij.eq_or_lt with rfl | hs
    · exact hl i
    exact recover_pair hh.1 (hl i) (hl j)
      ((overlap_eq hg.1 hh.1 (axis_ne _) (axis_ne _)).mp (hm.1 i j hs))
  · intro j i hij
    have he := (overlap_eq hg.1 hh.1 (axis_ne _) (axis_ne _)).mp (hm.2 i j hij)
    rw [code_corr hg, code_corr hh, hl i, he]

namespace Mixed

def left (a : Up ι) : Probe (Phase ι) :=
  if a.val.1 = a.val.2 then .cut (axis (.inl a.val.1))
  else .meet (axis (.inl a.val.1)) (axis (.inl a.val.2))

def right (a : Up ι) : Probe (Phase ι) :=
  .meet (axis (.inl a.val.1)) (axis (.inr a.val.2))

def design (ι : Type) [Fintype ι] [LinearOrder ι] : List (Probe (Phase ι)) :=
  schedule left ++ schedule right

theorem design_length : (design ι).length = budget ι := by
  rw [design, List.length_append, schedule_length, schedule_length, ← two_mul, up_card]

theorem fixed : Fixed readRank id (model ι) (design ι) := by
  intro G hg H hh he
  have hl (a : Up ι) := he (left a) (List.mem_append_left _ (in_schedule _ a))
  have hr (a : Up ι) := he (right a) (List.mem_append_right _ (in_schedule _ a))
  apply mixed_unique hg hh
  · intro i
    have h := hl ⟨(i,i), le_rfl⟩
    simp only [left, ↓reduceIte, readRank, energy_axis] at h
    exact (tail_inj hg.1.diag_pos.le hh.1.diag_pos.le).mp h
  · constructor
    · intro i j hij
      have h := hl ⟨(i,j), hij.le⟩
      simp only [left, ite_eq_right hij.ne, readRank] at h
      exact h
    · intro i j hij
      exact hr ⟨(i,j), hij⟩

end Mixed

theorem mixed_optimal [Nonempty ι] (n : ℕ) :
    Solves (readRank (α := Phase ι)) id n (model ι) ↔ budget ι ≤ n := by
  refine ⟨rank_lower, fun hn => (Mixed.fixed (ι := ι)).solves.extend ?_⟩
  rwa [Mixed.design_length]

end SymplecticTomography

