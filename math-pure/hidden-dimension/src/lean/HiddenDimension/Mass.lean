module

public import HiddenDimension.Flow

@[expose] public section

namespace LastCut
open Finset
variable {n : ℕ} {x : Grid n}

theorem dyad_pos (n : ℕ) : 0 < dyad n := pow_pos (by norm_num) n

theorem dyad_step (n : ℕ) : dyad (n+1) = 2 * dyad n := by
  unfold dyad
  rw [pow_succ']

theorem dyad_one (n : ℕ) : 1 ≤ dyad n :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

theorem dyad_mono {i j : ℕ} (h : i ≤ j) : dyad i ≤ dyad j :=
  pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h

theorem dyad_gap {i j : ℕ} (h : i < j) : dyad i + 1 ≤ dyad j := by
  have q := dyad_mono (show i+1 ≤ j from h)
  rw [dyad_step] at q
  linarith [dyad_one i]

noncomputable def charge (x : Grid n) (i j : Level n) :=
  (2 * dyad i.val - dyad j.val) * x i j

theorem Flow.telescopes (f : Flow x) : ∑ j, ∑ i, charge x i j = volume x := by
  unfold charge
  simp_rw [sub_mul, sum_sub_distrib]
  rw [sum_comm (f := fun j i => 2 * dyad i.val * x i j)]
  simp_rw [← mul_sum]
  rw [Fin.sum_univ_succ (fun i => 2 * dyad i.val * ∑ j, x i j),
    Fin.sum_univ_succ (fun j => dyad j.val * ∑ i, x i j)]
  have e : ∑ i : Fin n, 2 * dyad i.succ.val * ∑ j, x i.succ j =
      ∑ i : Fin n, dyad i.succ.val * ∑ k, x k i.succ := by
    apply sum_congr rfl
    intro i _
    rw [f.bal _ (Fin.succ_ne_zero i)]
    change 2 * _ * row x _ = _ * (2 * row x _)
    ring
  rw [e]
  simp [volume, row, f.zero,dyad]

noncomputable def headCell (x : Grid n) (i j : Level n) : ℝ :=
  if i = j ∧ j = Fin.last n then x i j else 0

noncomputable def rootCell (x : Grid n) (i j : Level n) : ℝ :=
  if i = j then x i j else 0

noncomputable def localHeight (x : Grid n) (i j : Level n) : ℝ :=
  headCell x i j - if i.val + 1 < j.val then x i j else 0

theorem sum_local (x : Grid n) : ∑ j, ∑ i, localHeight x i j = height x := by
  unfold localHeight
  simp_rw [sum_sub_distrib]
  have e (j : Level n) : ∑ i, headCell x i j =
      if j = Fin.last n then x j j else 0 := by
    by_cases u : j = Fin.last n <;> simp [headCell,u]
  simp_rw [e]
  simp [height,jumps]

theorem sum_roots (x : Grid n) : ∑ j, ∑ i, rootCell x i j = rootMass x := by
  simp [rootCell,rootMass]

theorem Frame.local_prices (f : Frame x) (i j : Level n) :
    dyad n * localHeight x i j ≤ charge x i j ∧
    charge x i j + rootCell x i j - localHeight x i j ≤ dyad n * rootCell x i j := by
  unfold charge localHeight headCell rootCell
  have h := f.pos i j
  by_cases d : i = j
  · subst i
    by_cases e : j = Fin.last n
    · subst j
      simp
      constructor <;> linarith
    · have hlt := lt_of_le_of_ne (Fin.le_last j) e
      have g := mul_le_mul_of_nonneg_right (dyad_gap (show j.val < n from hlt)) h
      simp [e]
      constructor <;> linarith [mul_nonneg (dyad_pos j.val).le h]
  · by_cases e : j < i
    · simp [f.low i j e]
    have hlt : i.val < j.val := show i < j from lt_of_le_of_ne (le_of_not_gt e) d
    have upper := mul_le_mul_of_nonneg_right (dyad_mono (show j.val ≤ n from Fin.le_last j)) h
    by_cases b : i.val+1 < j.val
    · have g := mul_le_mul_of_nonneg_right (dyad_gap b) h
      rw [dyad_step] at g
      simp [b,d]
      constructor <;> linarith [mul_nonneg (dyad_pos i.val).le h]
    · have eq : j.val = i.val+1 := by omega
      simp [d,eq,dyad_step]

theorem Flow.prices (f : Flow x) :
    dyad n * height x ≤ volume x ∧
    volume x + rootMass x - height x ≤ dyad n * rootMass x := by
  constructor
  · rw [← f.telescopes,← sum_local]
    simp_rw [mul_sum]
    exact sum_le_sum fun j _ => sum_le_sum fun i _ => (f.local_prices i j).1
  · have a := sum_le_sum (s := univ) fun (j : Level n) _ =>
      sum_le_sum (s := univ) fun (i : Level n) _ => (f.local_prices i j).2
    simp_rw [sum_sub_distrib,sum_add_distrib,← mul_sum] at a
    rwa [f.telescopes,sum_local,sum_roots] at a


def Count (z : ℝ) := ∃ k : ℕ, z = (k:ℝ)

theorem count_zero : Count 0 := ⟨0,by simp⟩

theorem Count.add {a b : ℝ} (u : Count a) (v : Count b) : Count (a+b) := by
  obtain ⟨r,rfl⟩ := u
  obtain ⟨s,rfl⟩ := v
  exact ⟨r+s, by simp⟩

theorem Count.sub {a b : ℝ} (u : Count a) (v : Count b) (h : b ≤ a) : Count (a-b) := by
  obtain ⟨r,rfl⟩ := u
  obtain ⟨s,rfl⟩ := v
  have k : s ≤ r := by exact_mod_cast h
  exact ⟨r-s, by simp [Nat.cast_sub k]⟩

theorem Count.unit {a : ℝ} (u : Count a) (h : 0 < a) : 1 ≤ a := by
  obtain ⟨s,rfl⟩ := u
  have v : 0 < s := by exact_mod_cast h
  exact_mod_cast (show 1 ≤ s from v)

theorem count_sum {α : Type} [Fintype α] {w : α → ℝ} (u : ∀ i, Count (w i)) :
    Count (∑ i, w i) := by
  unfold Count at u
  choose k h using u
  exact ⟨∑ i, k i, by simp [h]⟩

theorem Integral.jumps (u : Integral x) (j : Level n) : Count (LastCut.jumps x j) := by
  apply count_sum
  intro i
  split
  · exact u i j
  · exact count_zero

theorem Integral.height_ge (u : Integral x) (p : 0 < height x) : 1 ≤ height x := by
  have w : Count (x (Fin.last n) (Fin.last n)) := u _ _
  unfold height at *
  exact (w.sub (count_sum u.jumps) (sub_nonneg.mp p.le)).unit p

theorem Flow.price (f : Flow x) (u : Integral x) :
    dyad n * height x ≤ if dyad n ≤ volume x then volume x else 0 := by
  split
  · exact f.prices.1
  · rename_i h
    have a : height x ≤ 0 := by
      by_contra! p
      have g := mul_le_mul_of_nonneg_left (u.height_ge p) (dyad_pos n).le
      linarith [f.prices.1]
    exact mul_nonpos_of_nonneg_of_nonpos (dyad_pos n).le a

theorem Tree.price (t : Tree x) :
    (if dyad n ≤ volume x then volume x else 0) = dyad n * max (height x) 0 := by
  have v := t.toFlow.prices
  rw [t.trace] at v
  have h : height x ≤ 1 := by
    have a := single_le_sum (f := fun i => x i i) (fun i _ => t.pos i i) (mem_univ (Fin.last n))
    change _ ≤ rootMass x at a
    rw [t.trace] at a
    unfold height
    linarith [show 0 ≤ ∑ i, jumps x i from sum_nonneg (fun i _ => t.jumps_pos i)]
  by_cases hp : 0 < height x
  · have e := le_antisymm h (t.whole.height_ge hp)
    rw [max_eq_left hp.le]
    rw [e] at v ⊢
    rw [ite_eq_left (by linarith : dyad n ≤ volume x)]
    linarith
  · rw [max_eq_right (le_of_not_gt hp),mul_zero,ite_eq_right (by linarith : ¬dyad n ≤ volume x)]

end LastCut
