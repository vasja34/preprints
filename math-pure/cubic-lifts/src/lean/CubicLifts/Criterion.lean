module

public import CubicLifts.Heights
public import CubicLifts.Flex

/-! A necessary and sufficient test for a single primitive direction. -/
@[expose] public section
namespace CubicLifts
open Finset

variable {p k : ℕ} [Fact p.Prime]

abbrev Lifts (k : ℕ) (a : ZMod p × ZMod p) :=
  {c : Level p k × Level p k // pairMap (reduce p k) c = a}

def abscissae (a d : ZMod p × ZMod p) : Finset (ZMod p) :=
  (univ.filter fun P => cubic a P = 0 ∧ jet a d P = 0).image Prod.fst

theorem marks_iff (a d : ZMod p × ZMod p) : twoMarks a d ↔ 2 ≤ (abscissae a d).card := by
  rw [show 2 = 1+1 by rfl, ← Nat.lt_iff_add_one_le,one_lt_card_iff]
  simp only [abscissae,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨P,Q,hp,hq,hne⟩
    exact ⟨P.1,Q.1,⟨P,hp,rfl⟩,⟨Q,hq,rfl⟩,hne⟩
  · rintro ⟨_,_,⟨P,hp,rfl⟩,⟨Q,hq,rfl⟩,hne⟩
    exact ⟨P,Q,hp,hq,hne⟩

theorem three_ne (hp : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  have h : ¬p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 3 p).mp h)

theorem good_direction (hp : 5 ≤ p) {a : ZMod p × ZMod p} {d : Level p k × Level p k}
    (hs : smooth a) (hd : primitive d) (hm : twoMarks a (pairMap (reduce p k) d)) :
    Function.Injective (fun c : Lifts k a => harmonic c.val d) := by
  obtain ⟨P,Q,hP,hQ,hne⟩ := two_ordinary (two_ne hp) (three_ne hp) hs (prim_reduce _ hd) hm
  intro c c' he
  have hr := level_map p k
  have h := c'.property.trans c.property.symm
  rw [← c.property] at hs hP hQ
  exact Subtype.ext (two_rows hr hne (measured_row hp hs hd h hP he) (measured_row hp hs hd h hQ he))

/-- The inclusion of the last digit as an additive subgroup. -/
def digit (p k : ℕ) [Fact p.Prime] (i : ZMod p) : Level p k := stride p k * ↑i.val

theorem digit_injective (p k : ℕ) [Fact p.Prime] : Function.Injective (digit p k) := by
  have h (i : ZMod p) : (digit p k i).val = p^(k+1)*i.val := by
    rw [digit,stride,← Nat.cast_mul,ZMod.val_natCast_of_lt]
    exact (Nat.mul_lt_mul_of_pos_left i.val_lt (pow_pos (Fact.out : Nat.Prime p).pos
      (k+1))).trans_eq (pow_succ p (k+1)).symm
  intro i j he
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : Nat.Prime p).pos
    (k+1)) ((h i).symm.trans ((congrArg ZMod.val he).trans (h j))))

@[simp] theorem digit_zero (p k : ℕ) [Fact p.Prime] : digit p k 0 = 0 := by simp [digit]

@[simp] theorem reduce_digit (i : ZMod p) : reduce p k (digit p k i) = 0 := by simp [digit]

def perturb {a : ZMod p × ZMod p} (c : Lifts k a) (r : ZMod p) (i : ZMod p) : Lifts k a :=
  ⟨(c.val.1 + digit p k i, c.val.2 - digit p k i * ↑r.val), by
    simp only [pairMap, map_add, map_sub, map_mul,reduce_digit,zero_mul,add_zero,sub_zero]
    exact c.property⟩

theorem perturb_injective {a : ZMod p × ZMod p} (c : Lifts k a) (r : ZMod p) :
    Function.Injective (perturb c r) := by
  intro i j he
  apply digit_injective p k
  apply add_left_cancel (a := c.val.1)
  exact congrArg (fun x : Lifts k a => x.val.1) he

theorem one_row {K : Type} [Field K] {a d : K × K} (hm : ¬ twoMarks a d) :
    ∃ r, ∀ P, contact a d P → P.1 = r := by
  by_cases h : ∃ P, contact a d P
  · obtain ⟨P,hP⟩ := h
    exact ⟨P.1, fun Q hQ => by_contra fun he => hm ⟨Q,P,hQ,hP,he⟩⟩
  · exact ⟨0, fun P hP => (h ⟨P,hP⟩).elim⟩

theorem full_collision {a : ZMod p × ZMod p} (c : Lifts k a) (d : Level p k × Level p k)
    {r : ZMod p} (hm : ∀ P, contact a (pairMap (reduce p k) d) P → P.1 = r) (i : ZMod p) :
    profile c.val d = profile (perturb c r i).val d := by
  refine profile_preserved (level_map p k) ((perturb c r i).property.trans c.property.symm) ?_
  intro X hx
  rw [c.property] at hx
  have hr : reduce p k (X.1 - (r.val : Level p k)) = 0 := by
    rw [map_sub,map_natCast,ZMod.natCast_zmod_val,sub_eq_zero]
    exact hm _ hx
  have he := stride_kills p k hr
  simp only [cubic,perturb,digit]
  linear_combination - (i.val : Level p k)*he

/-- Each negative fibre contains at least p elements, including the original. -/
theorem collision_family {a : ZMod p × ZMod p} (c : Lifts k a) (d : Level p k × Level p k)
    (hm : ¬ twoMarks a (pairMap (reduce p k) d)) :
    ∃ f : ZMod p → Lifts k a, Function.Injective f ∧ f 0 = c ∧
      ∀ i, profile c.val d = profile (f i).val d := by
  obtain ⟨r,hr⟩ := one_row hm
  exact ⟨perturb c r,perturb_injective c r,by apply Subtype.ext; simp [perturb],
    full_collision c d hr⟩

theorem exact_criterion (hp : 5 ≤ p) {a : ZMod p × ZMod p} {d : Level p k × Level p k}
    (hs : smooth a) (hd : primitive d) :
    Function.Injective (fun c : Lifts k a => harmonic c.val d) ↔
      2 ≤ (abscissae a (pairMap (reduce p k) d)).card := by
  rw [← marks_iff]
  refine ⟨fun hi => ?_, good_direction hp hs hd⟩
  by_contra hm
  obtain ⟨X,hX⟩ := pair_onto (level_map p k) a
  let c : Lifts k a := ⟨X,hX⟩
  obtain ⟨f,hf,h₀,h⟩ := collision_family c d hm
  apply zero_ne_one (α := ZMod p)
  apply hf
  rw [h₀]
  apply hi
  change harmonic c.val d = harmonic (f 1).val d
  rw [harmonic_profile,harmonic_profile,h 1]

end CubicLifts
