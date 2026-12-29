module

public import FlagResolution.Spectrum
public import FlagResolution.Ramp

/-! # Ordered pairs of opposite scores and their threshold counts -/

@[expose] public section
noncomputable section
namespace FlagResolution.Scores
open Filter Topology

def below (x a : ℝ) : ℕ := if x < a then 1 else 0

theorem left (x a : ℝ) : ∀ᶠ b in 𝓝[<] a, below x b = below x a := by
  by_cases h : x < a
  · filter_upwards [Ioo_mem_nhdsLT h] with b e
    simp [below,h,e.1]
  · filter_upwards [self_mem_nhdsWithin] with b e
    have : b < a := e
    simp [below,h,not_lt.mpr ((le_of_not_gt h).trans' this.le)]

theorem mono (x : ℝ) : Monotone (below x) := by
  intro a b h
  unfold below
  split_ifs <;> first | omega | linarith

variable {m : ℕ}

def paired (v : Fin m → ℝ) : Spectrum (2*m) where
  lost a := ∑ j, (below (v j) a + below (-v j) a)
  mono := fun _ _ h => Finset.sum_le_sum fun _ _ => Nat.add_le_add (mono _ h) (mono _ h)
  le a := by
    calc
      _ ≤ ∑ _j : Fin m, (2:ℕ) := Finset.sum_le_sum fun _ _ => by
        unfold below
        split_ifs <;> decide
      _ = 2*m := by simp [mul_comm]
  low := by
    obtain ⟨a,ha⟩ := (eventually_all.mpr (fun j =>
      (eventually_le_atBot (v j)).and (eventually_le_atBot (-v j)))).exists
    exact ⟨a,Finset.sum_eq_zero fun j _ => by
      simp [below,not_lt.mpr (ha j).1,not_lt.mpr (ha j).2]⟩
  high := by
    obtain ⟨a,ha⟩ := (eventually_all.mpr (fun j =>
      (eventually_gt_atTop (v j)).and (eventually_gt_atTop (-v j)))).exists
    refine ⟨a,?_⟩
    calc
      _ = ∑ _j : Fin m, (2:ℕ) := Finset.sum_congr rfl fun j _ => by
        simp [below,(ha j).1,(ha j).2]
      _ = 2*m := by simp [mul_comm]
  left a := by
    have h := eventually_all.mpr (fun j => (left (v j) a).and (left (-v j) a))
    obtain ⟨b,lt,k⟩ := (eventually_mem_nhdsWithin.and h).exists
    exact ⟨b,lt,Finset.sum_congr rfl fun i _ => by rw [(k i).1,(k i).2]⟩

def score (r : ℝ) (u : Fin m → ℝ) (j : Fin m) := r * ((j.val:ℝ) + u j) / m

def valid (u : Fin m → ℝ) := ∀ j, 0 < u j ∧ u j < 1

def train (r : ℝ) (u : Fin m → ℝ) := paired (score r u)

variable {u : Fin m → ℝ} {r : ℝ} (hr : 0 < r) (hu : valid u) (hm : 0 < m)

include hr hu in
theorem score_bounds (j : Fin m) : 0 < score r u j ∧ score r u j < r := by
  have mpos : (0:ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have x : (j.val:ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
  obtain ⟨l,h⟩ := hu j
  unfold score
  exact ⟨by positivity,(div_lt_iff₀ mpos).mpr (mul_lt_mul_of_pos_left (by linarith) hr)⟩

include hr hu hm in
theorem upper {a : ℝ} (h : r ≤ a) : (train r u).frac a = 0 := by
  have e : (train r u).lost a = 2*m := by
    change (∑ j, (below (score r u j) a + below (-score r u j) a)) = _
    calc
      _ = ∑ _j : Fin m, (2:ℕ) := Finset.sum_congr rfl fun j _ => by
        obtain ⟨l,k⟩ := score_bounds hr hu j
        simp [below,k.trans_le h,show -score r u j < a by linarith]
      _ = 2*m := by simp [mul_comm]
  rw [Spectrum.frac,e,div_self (by positivity),sub_self]

include hr hu in
theorem lower {a : ℝ} (h : a ≤ -r) : (train r u).frac a = 1 := by
  have e : (train r u).lost a = 0 := by
    change (∑ j, (below (score r u j) a + below (-score r u j) a)) = _
    apply Finset.sum_eq_zero
    intro j _
    obtain ⟨l,k⟩ := score_bounds hr hu j
    simp only [below,ite_eq_right (show ¬ score r u j < a by linarith),
      ite_eq_right (show ¬ -score r u j < a by linarith),Nat.add_zero]
  simp [Spectrum.frac,e]

end FlagResolution.Scores
