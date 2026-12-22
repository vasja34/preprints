module

public import CubicLifts.Criterion

/-! The particular smooth reduction at 37. A single direction always
fails here, whereas a fixed pair of directions distinguishes all lifts. -/

@[expose] public section
namespace CubicLifts

instance prime37 : Fact (Nat.Prime 37) := ⟨by decide +kernel⟩
def exceptional : ZMod 37 × ZMod 37 := (0,9)
theorem smooth37 : smooth exceptional := by unfold smooth exceptional; decide

def anchor37 (m : ZMod 37) : ZMod 37 :=
  (([0,8,26,30,4,0,35,3,17,0,23,6,0,0,22,1,0,10,0,0,10,0,1,22,0,0,6,23,0,
    17,3,35,0,4,30,26,8] : List ℕ)[m.val]?.getD 0 : ℕ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem single37 : ∀ m x : ZMod 37,
    slopeEquation exceptional (-m,1) x = 0 → x = anchor37 m := by
  decide +kernel

theorem no_zero37 : ∀ x : ZMod 37, cubic exceptional (x,0) ≠ 0 := by decide +kernel

theorem slopes37 :
    (Finset.univ.filter (fun m : ZMod 37 =>
      (abscissae exceptional (-m,1)).Nonempty)).card = 25 := by
  have eq : (Finset.univ.filter (fun m : ZMod 37 => (abscissae exceptional (-m,1)).Nonempty)) =
      (Finset.univ.filter (fun m : ZMod 37 =>
        slopeEquation exceptional (-m,1) (anchor37 m) = 0)) := by
    ext m
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨P,hp,rfl⟩ := Finset.mem_image.mp hx
      have e := slope_contact (c := exceptional) (d := (-m,1)) (Finset.mem_filter.mp hp).2
      rwa [single37 m _ e] at e
    · intro e
      obtain ⟨y,hy⟩ : ∃ y, contact exceptional (-m,1) (anchor37 m,y) := by
        by_cases h : m = 0
        · subst m; exact ⟨3,by unfold contact cubic jet exceptional anchor37; decide⟩
        exact slope_point (by decide) (neg_ne_zero.mpr h) e
      exact ⟨_,Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,rfl⟩⟩
  rw [eq]
  decide +kernel

theorem no_pair37 (d : ZMod 37 × ZMod 37) (hd : primitive d) :
    ¬ twoMarks exceptional d := by
  rintro ⟨P,Q,hP,hQ,hne⟩
  by_cases hv : d.2 = 0
  · have hu := hd.elim IsUnit.ne_zero (fun h => (h.ne_zero hv).elim)
    have hj := hP.2
    rw [jet,hv,zero_mul,zero_add] at hj
    have hy : P.2 = 0 := (mul_eq_zero.mp hj).resolve_left (mul_ne_zero (by decide) hu)
    exact no_zero37 P.1 (by rw [show (P.1,0) = P by exact Prod.ext rfl hy.symm]; exact hP.1)
  let m := -d.1 / d.2
  have bound (X) (hx : contact exceptional d X) : X.1 = anchor37 m := by
    apply single37
    apply slope_contact (P := X)
    refine ⟨hx.1,?_⟩
    have hj := hx.2
    simp only [jet,m,neg_div,neg_neg] at hj ⊢
    field_simp
    linear_combination hj
  exact hne ((bound P hP).trans (bound Q hQ).symm)

theorem collision37 {k : ℕ} (d : Level 37 k × Level 37 k) (hd : primitive d)
    (c : Lifts k exceptional) :
    ∃ f : ZMod 37 → Lifts k exceptional, Function.Injective f ∧ f 0 = c ∧
      ∀ i, profile c.val d = profile (f i).val d :=
  collision_family c d (no_pair37 _ (prim_reduce _ hd))

theorem failure37 {k : ℕ} (d : Level 37 k × Level 37 k) (hd : primitive d) :
    ¬ Function.Injective (fun c : Lifts k exceptional => harmonic c.val d) := by
  rw [exact_criterion (by decide) smooth37 hd,← marks_iff]
  exact no_pair37 _ (prim_reduce _ hd)

theorem two_directions37 (k : ℕ) :
    Function.Injective (fun c : Lifts k exceptional =>
      (harmonic c.val (-1,1),harmonic c.val (-3,1))) := by
  intro c c' eq
  have hr := level_map 37 k
  have hc := c'.property.trans c.property.symm
  have hs : smooth (pairMap (reduce 37 k) c.val) := by rw [c.property]; exact smooth37
  have h₁ : ordinary (pairMap (reduce 37 k) c.val)
      (pairMap (reduce 37 k) (-1,1)) (8,22) := by
    rw [c.property]
    simp only [pairMap,map_neg,map_one]
    unfold ordinary contact bend jet cubic exceptional; decide
  have h₂ : ordinary (pairMap (reduce 37 k) c.val)
      (pairMap (reduce 37 k) (-3,1)) (30,6) := by
    rw [c.property]
    simp only [pairMap,map_neg,map_one,map_ofNat]
    unfold ordinary contact bend jet cubic exceptional; decide
  exact Subtype.ext (two_rows hr (by decide : (8 : ZMod 37) ≠ 30)
    (measured_row (by decide) hs (Or.inr isUnit_one) hc h₁ (congrArg Prod.fst eq))
    (measured_row (by decide) hs (Or.inr isUnit_one) hc h₂ (congrArg Prod.snd eq)))

end CubicLifts
