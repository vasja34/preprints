module

public import CubicLifts.Separation

/-! Attain the lower bound by moving both heights one step and
choosing the better of the two matchings of endpoints. -/
@[expose] public section
namespace CubicLifts.Spacing
noncomputable section
variable {p k : ℕ} [Fact p.Prime] {r s : ZMod p} {u v : ℂ}

def forward (x : Above k r) : Above k r :=
  ⟨x.val+p, by rw [map_add,x.property,map_natCast,ZMod.natCast_self,add_zero]⟩

theorem forward_ne (hp : 5 ≤ p) (x : Above k r) : forward x ≠ x := by
  intro e
  exact shift_p x.val hp (congrArg Subtype.val e.symm)

theorem step_norm (hp : 5 ≤ p) (hu : u^2 = 1) (x : Above k r) :
    ‖point u (forward x).val-point u x.val‖ = chord (p^(k+2)) p := by
  rw [distance hu]
  change chord (p^(k+2)) (steps (x.val+(p : Level p k)-x.val)) = _
  rw [add_sub_cancel_left,step_p k hp]

theorem arrange (k : ℕ) (hp : 5 ≤ p) (r s : ZMod p) :
    ∃ (x : Above k r) (y : Above k s),
      steps ((forward x).val+x.val-((forward y).val+y.val)) = steps (2*(r-s)) := by
  obtain ⟨w,hw,hd⟩ := nearest k (2*(r-s))
  obtain ⟨z,hz⟩ := (level_map p k).onto s
  have h₂ : IsUnit (2 : Level p k) := (level_map p k).unit (by rw [map_ofNat];exact two_ne hp)
  obtain ⟨c,hc⟩ := h₂
  let a := (↑c⁻¹ : Level p k)*w
  have ha : 2*a = w := by rw [← hc,show a = (↑c⁻¹ : Level p k)*w from rfl,← mul_assoc,Units.mul_inv,one_mul]
  have hr : reduce p k (a+z) = r := by
    have h := congrArg (reduce p k) ha
    rw [map_mul,map_ofNat,hw] at h
    rw [map_add,hz,mul_left_cancel₀ (two_ne hp) h,sub_add_cancel]
  refine ⟨⟨a+z,hr⟩,⟨z,hz⟩,?_⟩
  dsimp only [forward]
  rw [show a+z+(p : Level p k)+(a+z)-(z+(p : Level p k)+z) = w by rw [← ha]; ring,hd]

theorem equal_sides {a b c d : ℂ} (ha : a ≠ b) (hb : c ≠ d)
    {m l : ℝ} (hx : ‖a-b‖ = m) (hy : ‖c-d‖ = m)
    (h : ‖ray a b + ray c d‖ = l ∨ ‖ray a b - ray c d‖ = l) :
    ‖a+c-(b+d)‖ = m*l ∨ ‖a+d-(b+c)‖ = m*l := by
  have h₁ := restore ha
  have h₂ := restore hb
  rw [hx] at h₁
  rw [hy] at h₂
  have hm : 0 ≤ m := hx ▸ norm_nonneg _
  rcases h with h|h
  · left
    rw [← h,← Real.norm_of_nonneg hm,← norm_smul,smul_add,h₁,h₂,sub_add_sub_comm]
  · right
    rw [← h,← Real.norm_of_nonneg hm,← norm_smul,smul_sub,h₁,h₂]
    congr 1
    ring

theorem pair_equal (k : ℕ) (hp : 5 ≤ p) (hne : r-s ≠ s-r) (hu : u^2 = 1) (hv : v^2 = 1) :
    ∃ (x x' : Above k r) (y y' : Above k s), (x,y) ≠ (x',y') ∧
      ‖pairSum u v x y-pairSum u v x' y'‖ = gap k r s := by
  obtain ⟨x,y,h⟩ := arrange k hp r s
  have ha := distinct (forward_ne hp x) hu
  have hb := distinct (forward_ne hp y) hv
  have h₁ := balance (unit_ray ha) (unit_ray hb)
  have h₂ := angles hu hv ha hb
  dsimp only at h₂
  rw [h] at h₂
  have hh := congrArg (fun z : ℝ => z^2) h₂
  rw [chord_half] at hh
  have h₃ := angle_eq (norm_nonneg _) (norm_nonneg _) (lengths k hp hne).2.1.le h₁ hh
  rcases equal_sides ha hb (step_norm hp hu x) (step_norm hp hv y) h₃ with e|e
  · exact ⟨forward x,x,forward y,y,fun h => forward_ne hp x (congrArg Prod.fst h),e⟩
  · exact ⟨forward x,x,y,forward y,fun h => forward_ne hp x (congrArg Prod.fst h),e⟩

end
end CubicLifts.Spacing
