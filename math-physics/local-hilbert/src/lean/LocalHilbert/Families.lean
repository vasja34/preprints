module

public import LocalHilbert.Tail

/-! Finite additive families of full-rank directions. The index zero supplies
a vanishing energy. Its inclusion makes the exact two-way split transparent. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open Finset Module
open scoped Classical
variable {k : ℕ} {R : Type} [AddCommGroup R] [Fintype R]
variable {T : R →+ Mat k}

def width (R : Type) [Fintype R] : ℝ := Fintype.card R

theorem width_pos (R : Type) [Fintype R] [Nonempty R] : 0 < width R := by
  unfold width
  positivity

theorem width_two (R : Type) [Fintype R] [Nontrivial R] : 2 ≤ width R := by
  unfold width
  exact_mod_cast Fintype.one_lt_card (α:=R)

def Free (T : R →+ Mat k) := ∀ a, a ≠ 0 → ∃ e : Vec k ≃ₗ[Bit] Vec k, T a = e.toLinearMap

omit [Fintype R] in
theorem free_left (hT : Free T) {a : R} (ha : a ≠ 0) (X : Mat k) :
    rank (T a * X) = rank X := by
  obtain ⟨e,h⟩ := hT a ha
  rw [h]
  exact post_rank _ _

omit [Fintype R] in
theorem free_right (hT : Free T) {a : R} (ha : a ≠ 0) (X : Mat k) :
    rank (X * T a) = rank X := by
  obtain ⟨e,h⟩ := hT a ha
  have hr : LinearMap.range (X * T a) = LinearMap.range X := by
    rw [h]
    exact LinearMap.range_comp_of_range_eq_top _ e.range
  rw [rank,hr]
  rfl

omit [Fintype R] in
theorem free_one (hT : Free T) {a : R} (ha : a ≠ 0) : rank (T a) = k := by
  simpa only [mul_one,rank_id] using free_left hT ha 1

omit [Fintype R] in
theorem free_inj (hk : 0 < k) (hT : Free T) : Function.Injective T := by
  intro a b h
  by_contra hn
  have he := free_one hT (sub_ne_zero.mpr hn)
  rw [map_sub,h,sub_self,(rank_zero _).mpr rfl] at he
  exact hk.ne he

theorem halves (f : R → Bit) (hf : ∀ a b, f (a+b) = f a + f b) :
    (∑ a, hit (f a)) = 0 ∨ (∑ a, hit (f a)) = width R / 2 := by
  by_cases h : ∀ b, f b = 0
  · exact Or.inl (by simp [h])
  obtain ⟨b,hb⟩ := not_forall.mp h
  have he := Equiv.sum_comp (Equiv.addRight b) (fun a => hit (f a))
  have hp (a) : hit (f (a+b)) = 1 - hit (f a) := by
    rw [hf,(bit_cases _).resolve_left hb]
    rcases bit_cases (f a) with ha|ha <;> simp [ha,char_two (1 : Bit)]
  simp only [Equiv.coe_addRight,hp,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    mul_one] at he
  right
  unfold width
  linarith

theorem changes_zero (k : ℕ) : changes (0 : Mat k) = 0 := by
  simp [changes,tr]

theorem changes_pos (B : Mat k) : 0 ≤ changes B :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (by unfold hit; split <;> norm_num) (by unfold hit; split <;> norm_num)

theorem changes_lower {B : Mat k} (hn : rank B ≠ 0) :
    size k/4 * (size k/2 + hit (tr B)) ≤ changes B := by
  by_cases h : rank B = 1
  · exact le_of_eq (unit_changes h).symm
  have hf : (2:ℝ)^2 ≤ 2^rank B := pow_le_pow_right₀ (by norm_num) (by omega)
  have h₀ := rank_null B
  have h₁ : hit (tr B) ≤ 1 := by unfold hit; split <;> norm_num
  rw [count_changes]
  apply mul_le_mul_of_nonneg_left _ (by have := size_pos k; positivity)
  nlinarith [null_pos B,null_pos (1+B)]
def nz (a : R) : ℝ := if a = 0 then 0 else 1

theorem nz_sum (R : Type) [AddCommGroup R] [Fintype R] :
    ∑ a : R, nz a = width R - 1 := by
  have he (a : R) : nz a = 1 - (if a=0 then 1 else 0) := by
    unfold nz
    split <;> norm_num
  simp [he,sum_sub_distrib,width]

def budget (R : Type) [Fintype R] (k : ℕ) := size k * ((width R - 1)*size k + width R) / 8
def factor (R : Type) [Fintype R] (k : ℕ) :=
  2*width R*(size k-1)/((width R-1)*size k + width R)

variable [Nontrivial R]

theorem budget_pos (R : Type) [Fintype R] [Nontrivial R] (k : ℕ) :
    0 < budget R k := by
  have h : 0 < width R - 1 := by linarith [width_two R]
  have := width_pos R
  have := size_pos k
  unfold budget
  positivity

theorem factor_key (R : Type) [Fintype R] [Nontrivial R] (k : ℕ) :
    budget R k * factor R k = width R/2 * weight k := by
  have h : 0 < width R - 1 := by linarith [width_two R]
  have hm := width_pos R
  have hn := size_pos k
  unfold budget factor weight
  field_simp
  ring

omit [Nontrivial R] in
theorem spectrum_bound (hT : Free T) (B : Mat k) :
    budget R k * (∑ a, hit (tr (B*T a))) ≤ width R/2 * (∑ a, changes (B*T a)) := by
  have hp := width_pos R
  by_cases h : rank B = 0
  · simp [(rank_zero _).mp h,changes_zero,tr]
  have he := halves (fun a => tr (B*T a)) (by
    intro a b
    rw [map_add,mul_add,tr,map_add]
    rfl)
  rcases he with hh|hh
  · rw [hh,mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => changes_pos _)
  rw [hh,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb : ∑ a, size k/4 * (nz a * (size k/2) + hit (tr (B*T a))) ≤
      ∑ a, changes (B*T a) := by
    apply sum_le_sum
    intro a _
    by_cases ha : a=0
    · simp [ha,nz,tr,changes_zero]
    rw [nz,ite_eq_right ha,one_mul]
    exact changes_lower (by rw [free_right hT ha]; exact h)
  rw [← mul_sum,sum_add_distrib,←sum_mul,nz_sum,hh] at hb
  unfold budget
  linarith only [hb]

end LocalHilbert
