module
public import Calibration.Core
public section
noncomputable section
namespace Calibration

def flatten (l r t : ℝ) := if l < t ∧ t < r then l else t

theorem flatten_mono (l r : ℝ) : Monotone (flatten l r) := by
  intro x y h
  unfold flatten
  split_ifs <;> grind

theorem empty_cell (l : List (ℝ × ℝ)) (N : ℕ) (h : l.length ≤ N) :
    ∃ x : ℝ, 0 ≤ x ∧ x + 1/(N+1:ℝ) ≤ 1 ∧
      ∀ u ∈ l, ¬(x < u.1 ∧ u.1 < x + 1/(N+1:ℝ)) := by
  classical
  let f := fun u : ℝ × ℝ => ⌊u.1 * (N+1:ℝ)⌋₊
  have hc : (l.map f).toFinset.card < (Finset.range (N+1)).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt (List.toFinset_card_le _) (by simpa using Nat.lt_succ_of_le h)
  obtain ⟨k,hk,hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have hN : 0 < (N+1:ℝ) := by positivity
  have he : (k:ℝ)/(N+1:ℝ) + 1/(N+1:ℝ) = (k+1:ℝ)/(N+1:ℝ) := (add_div ..).symm
  refine ⟨(k:ℝ)/(N+1:ℝ), by positivity, ?_, ?_⟩
  · rw [he, div_le_iff₀ hN, one_mul]
    exact_mod_cast Finset.mem_range.mp hk
  intro u hu hx
  rw [he, div_lt_iff₀ hN, lt_div_iff₀ hN] at hx
  have hf : f u = k := Nat.floor_eq_iff (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]) |>.mpr
    ⟨hx.1.le, hx.2⟩
  exact hm (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,hf⟩))

theorem zero_required {a e b : ℝ} {N : ℕ} (ha : 1 < a) (he : 0 ≤ e)
    {A : (ℝ → ℝ) → List (ℝ × ℝ)} (hA : plan a N A)
    (hb : ∀ C, Monotone C → passes C e (A C) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |defect C t| ≤ b) :
    ∃ u ∈ A id, u.1 = 0 := by
  by_contra! hn
  let M := |b|+1
  have hm : 0 < M := by unfold M; positivity
  let G := fun t : ℝ => if t ≤ 0 then t-M else t
  have hg : Monotone G := by
    intro x y h
    unfold G
    split_ifs <;> linarith
  have hh : ∀ u ∈ A id, G u.1 = id u.1 ∧ G (u.1+u.2) = id (u.1+u.2) := by
    intro u hu
    obtain ⟨hl,_,hr⟩ := (hA.2 id).2 _ hu
    have hs := lt_of_le_of_ne hl (hn u hu).symm
    exact ⟨ite_eq_right hs.not_ge,ite_eq_right (by rcases hr with h|h <;> linarith)⟩
  have hp : passes G e (A G) := by
    rw [stable hA.1 id G hh]
    intro u hu
    rw [real_query,(hh u hu).1,(hh u hu).2]
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using he
  have h := (abs_le.mp (hb G hg hp 1 ⟨zero_le_one,le_rfl⟩)).2
  norm_num [defect,G,M] at h
  linarith [le_abs_self b]

theorem budget_lower {a e b : ℝ} {N : ℕ} (ha : 1 < a) (he : 0 ≤ e)
    (h : cert a N e b) : 1/(N:ℝ) ≤ b := by
  obtain ⟨A,hA,hb⟩ := h
  obtain ⟨hN,hl⟩ := hA.2 id
  have hp : passes id e (A id) := by simpa [passes, defect] using
    (show ∀ u ∈ A id, (0:ℝ) ≤ e from fun _ _ => he)
  have hb0 := hb id monotone_id hp 0 ⟨le_rfl, zero_le_one⟩
  simp [defect] at hb0
  obtain ⟨v,hv,hv0⟩ := zero_required ha he hA hb
  let keep := fun u : ℝ × ℝ => decide (u.1 ≠ 0)
  have hlen : ((A id).filter keep).length < (A id).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨v,hv,by simp [keep,hv0]⟩
  have hn : 0 < N := by omega
  obtain ⟨x,hx,hr,hu⟩ := empty_cell ((A id).filter keep) (N-1) (by omega)
  rw [Nat.cast_pred hn,sub_add_cancel] at hr hu
  let r := x + 1/(N:ℝ)
  let F := flatten x r
  have agree : ∀ u ∈ A id, F u.1 = id u.1 ∧ F (u.1+u.2) = id (u.1+u.2) := by
    intro u hmem
    have out : ¬(x < u.1 ∧ u.1 < r) := by
      intro h'
      have hpos := hx.trans_lt h'.1
      exact hu u (List.mem_filter.mpr ⟨hmem,by simp [keep,hpos.ne']⟩) h'
    refine ⟨ite_eq_right out, ite_eq_right ?_⟩
    obtain ⟨hg,_,hh⟩ := hl u hmem
    dsimp [r]
    rcases hh with hu' | hu' <;> intro h' <;> linarith [h'.2]
  have pf : passes F e (A F) := by
    rw [stable hA.1 _ _ agree]
    intro u hmem
    rw [real_query, (agree u hmem).1, (agree u hmem).2]
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using he
  by_contra! hh
  let t := (r + x + b)/2
  have hxt : x < t := by dsimp [t,r]; linarith
  have htr : t < r := by dsimp [t,r]; linarith
  have hit := hb F (flatten_mono _ _) pf t ⟨hx.trans hxt.le,htr.le.trans hr⟩
  have ht : F t = x := ite_eq_left ⟨hxt,htr⟩
  have hz : F 0 = 0 := ite_eq_right (fun h' => hx.not_gt h'.1)
  rw [defect,ht,hz] at hit
  have hloss := (abs_le.mp hit).1
  dsimp [t,r] at hloss
  linarith

end Calibration
