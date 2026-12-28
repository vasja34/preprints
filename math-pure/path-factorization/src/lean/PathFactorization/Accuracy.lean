module

public import PathFactorization.Discrepancy
public import PathFactorization.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Deterministic coordinates for compactness and finite nets. -/
@[expose] public section
noncomputable section
namespace PathFactorization.Table
open Finset Information
open scoped Classical

variable {X : Type} [Fintype X] {P R : Chain X} {T : Table}

theorem loss_control {a b : ℝ} (h : b < a) :
    T.loss a b * (a - b)^2 ≤ T.energy := by
  rw [loss,sum_mul,energy]
  refine sum_le_sum fun c hc => ?_
  have hp := T.pos c hc
  split_ifs with h₁ h₂ h₂
  · linarith [h₁.1,h₂.2]
  · rw [add_zero]
    apply mul_le_mul_of_nonneg_left _ hp
    exact pow_le_pow_left₀ (sub_nonneg.mpr h.le) (by linarith [h₁.1,h₁.2]) 2
  · rw [zero_add,← neg_sq (c.1-c.2)]
    apply mul_le_mul_of_nonneg_left _ hp
    exact pow_le_pow_left₀ (sub_nonneg.mpr h.le) (by linarith [h₂.1,h₂.2]) 2
  · simp [mul_nonneg hp (sq_nonneg _)]

theorem loss_realized {a b : ℝ} {c : ℝ × ℝ} (hc : c ∈ T.cells) (hp : 0 < T.mass c)
    (hit : (c.2 < b ∧ a ≤ c.1) ∨ (c.1 < b ∧ a ≤ c.2)) :
    0 < T.loss a b := by
  refine sum_pos' (fun u hu => ?_) ⟨c,hc,?_⟩
  · have h := T.pos u hu
    split_ifs <;> positivity
  · split_ifs <;> first | positivity | tauto

theorem mass_total [Nonempty X] (h : T.Represents P R) (p : Stair P) (r : Stair R) :
    (∑ c ∈ T.cells, T.mass c) = Real.log (Fintype.card X) := by
  obtain ⟨a,ha⟩ := p.low
  obtain ⟨b,hb⟩ := p.high
  obtain ⟨u,hu⟩ := r.low
  obtain ⟨w,hw⟩ := r.high
  obtain ⟨l,hl⟩ := T.levels.finite_toSet.bddBelow
  obtain ⟨k,hk⟩ := T.levels.finite_toSet.bddAbove
  let s := min l (min a u)
  let t := max (k+1) (max b w)
  have h₁ : P s = ⊥ := eq_bot_iff.mpr ((p.monotone
    ((min_le_right l (min a u)).trans (min_le_left _ _))).trans_eq ha)
  have h₂ : R s = ⊥ := eq_bot_iff.mpr ((r.monotone
    ((min_le_right l (min a u)).trans (min_le_right _ _))).trans_eq hu)
  have h₃ : P t = ⊤ := top_unique (hb.symm.le.trans (p.monotone
    ((le_max_left b w).trans (le_max_right _ _))))
  have h₄ : R t = ⊤ := top_unique (hw.symm.le.trans (r.monotone
    ((le_max_right b w).trans (le_max_right _ _))))
  have he : T.loss s t = ∑ c ∈ T.cells, (T.mass c + T.mass c) := by
    refine sum_congr rfl fun c hc => ?_
    have hf : c.1 ∈ T.levels := mem_union_left _ (mem_image_of_mem Prod.fst hc)
    have hg : c.2 ∈ T.levels := mem_union_right _ (mem_image_of_mem Prod.snd hc)
    have hs : s ≤ l := min_le_left _ _
    have ht : k < t := lt_of_lt_of_le (by linarith : k < k+1) (le_max_left _ _)
    rw [ite_eq_left (And.intro (lt_of_le_of_lt (hk hg) ht) (hs.trans (hl hf))),
      ite_eq_left (And.intro (lt_of_le_of_lt (hk hf) ht) (hs.trans (hl hg)))]
  rw [h s t,h₁,h₂,h₃,h₄,full_entropy,sum_add_distrib] at he
  linarith

variable {f g : X × X → ℝ}

theorem merge_gap (hf : Valid f) (hg : Valid g)
    (h : T.Represents (decode hf) (decode hg)) {i j : X} {a b : ℝ}
    (ha : a ≤ f (i,j)) (hb : g (i,j) < b) (hab : b < a) :
    minimum (Fintype.card X) * (a-b)^2 ≤ T.energy := by
  have hn : ¬decode hf a i j := by
    rintro (hij|ht)
    · subst j
      linarith [hf.1 i,hg.1 i]
    exact ha.not_gt ht
  have hs := split_cost (decode hf a) (decode hg b) (Or.inr hb) hn
  apply le_trans _ (loss_control (T := T) hab)
  rw [h]
  exact mul_le_mul_of_nonneg_right (hs.trans (le_add_of_nonneg_right (given_nonneg _ _)))
    (sq_nonneg _)

theorem switched (h : T.Represents P R) : T.Represents R P := by
  intro a b
  rw [h,add_comm]

theorem lower_side [Nonempty X] (hf : Valid f) (hg : Valid g)
    (h : T.Represents (decode hf) (decode hg)) (i j : X) :
    f (i,j) - g (i,j) ≤ √T.energy / √(minimum (Fintype.card X)) := by
  have hp := minimum_pos (Fintype.card_pos (α := X))
  have hu := Real.sqrt_pos.mpr hp
  have hn := T.energy_nonneg
  by_contra! ht
  obtain ⟨b,hl,hh⟩ := exists_between (show g (i,j) <
    f (i,j) - √T.energy / √(minimum (Fintype.card X)) by linarith)
  have ha : b < f (i,j) := by
    linarith [show 0 ≤ √T.energy / √(minimum (Fintype.card X)) by positivity]
  have he := merge_gap hf hg h le_rfl hl ha
  have hx : √T.energy / √(minimum (Fintype.card X)) < f (i,j)-b := by linarith
  have hs := pow_lt_pow_left₀ ((div_lt_iff₀ hu).mp hx) (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt hn,mul_pow,Real.sq_sqrt hp.le] at hs
  linarith

theorem lower [Nonempty X] (hf : Valid f) (hg : Valid g)
    (h : T.Represents (decode hf) (decode hg)) :
    dist f g ≤ √T.energy / √(minimum (Fintype.card X)) := by
  rw [dist_pi_le_iff (by positivity)]
  rintro ⟨i,j⟩
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨lower_side hf hg h i j,lower_side hg hf (switched h) i j⟩

theorem vanish_outside (hf : Valid f) (hg : Valid g)
    (h : T.Represents (decode hf) (decode hg)) {a b : ℝ} (hsep : dist f g ≤ a-b) :
    T.loss a b = 0 := by
  have h₁ : decode hg b ≤ decode hf a := by
    intro i j h'
    have hh := (dist_pi_le_iff (dist_nonneg (x:=f) (y:=g))).mp le_rfl (i,j)
    rw [Real.dist_eq,abs_sub_le_iff] at hh
    exact Or.imp id (fun h'' => by linarith [hh.1]) h'
  have h₂ : decode hf b ≤ decode hg a := by
    intro i j h'
    have hh := (dist_pi_le_iff (dist_nonneg (x:=f) (y:=g))).mp le_rfl (i,j)
    rw [Real.dist_eq,abs_sub_le_iff] at hh
    exact Or.imp id (fun h'' => by linarith [hh.2]) h'
  rw [h,given_zero h₁,given_zero h₂,zero_add]

theorem upper [Nonempty X] (hf : Valid f) (hg : Valid g)
    (h : T.Represents (decode hf) (decode hg)) :
    √T.energy ≤ √(Real.log (Fintype.card X)) * dist f g := by
  have hm : (1:ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos (α:=X)
  have hn := Real.log_nonneg hm
  rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt hn,
    ← mass_total h (decode_stair hf) (decode_stair hg),sum_mul]
  refine ⟨by positivity,sum_le_sum fun c hc => ?_⟩
  rcases (T.pos c hc).eq_or_lt with h₀|h₀
  · simp [← h₀]
  have he : |c.1-c.2| ≤ dist f g := by
    rw [abs_sub_le_iff]
    constructor
    · by_contra! hs
      have hl := loss_realized (a:=c.1) (b:=c.1-dist f g) hc h₀ (Or.inl ⟨by linarith,le_rfl⟩)
      rw [vanish_outside hf hg h (by linarith : dist f g ≤ c.1-(c.1-dist f g))] at hl
      exact lt_irrefl _ hl
    · by_contra! hs
      have hl := loss_realized (a:=c.2) (b:=c.2-dist f g) hc h₀ (Or.inr ⟨by linarith,le_rfl⟩)
      rw [vanish_outside hf hg h (by linarith : dist f g ≤ c.2-(c.2-dist f g))] at hl
      exact lt_irrefl _ hl
  refine mul_le_mul_of_nonneg_left ?_ h₀.le
  simpa using pow_le_pow_left₀ (abs_nonneg _) he 2

end PathFactorization.Table
