module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Endomorphisms of the labelled binary vector space. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open Finset Module
abbrev Bit := ZMod 2
abbrev Vec (k : ℕ) := Fin k → Bit
abbrev Mat (k : ℕ) := Module.End Bit (Vec k)
abbrev Form (k : ℕ) := Module.Dual Bit (Vec k)

noncomputable scoped instance matFinite (k : ℕ) : Fintype (Mat k) :=
  Fintype.ofInjective (fun b : Mat k => (b : Vec k → Vec k)) DFunLike.coe_injective
noncomputable scoped instance formFinite (k : ℕ) : Fintype (Form k) :=
  Fintype.ofInjective (fun b : Form k => (b : Vec k → Bit)) DFunLike.coe_injective

variable {k : ℕ}

def size (k : ℕ) : ℝ := 2^k

theorem size_pos (k : ℕ) : 0 < size k := by unfold size; positivity

theorem size_ge (k : ℕ) : 1 ≤ size k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
theorem size_two (hk : 0 < k) : 2 ≤ size k := by
  exact le_self_pow₀ (by norm_num) (by omega : k ≠ 0)

theorem bit_cases (s : Bit) : s = 0 ∨ s = 1 := (by decide : ∀ b : ZMod 2, b=0 ∨ b=1) s

theorem char_two {W : Type} [AddCommGroup W] [Module Bit W] (v : W) : v+v = 0 := by
  rw [← two_smul Bit,show (2 : Bit) = 0 by decide,zero_smul]

theorem neg_vec {W : Type} [AddCommGroup W] [Module Bit W] (v : W) : -v = v :=
  neg_eq_of_add_eq_zero_left (char_two v)

theorem vec_card (k : ℕ) : Fintype.card (Vec k) = 2^k := by
  simp [Vec,Bit,ZMod.card]

theorem form_card (k : ℕ) : Fintype.card (Form k) = 2^k := by
  rw [Module.card_eq_pow_finrank (K:=Bit),Subspace.dual_finrank_eq,finrank_pi]
  simp [Bit,ZMod.card]

def rank (B : Mat k) := finrank Bit (LinearMap.range B)

def tr (B : Mat k) := LinearMap.trace Bit (Vec k) B

def dyad (u : Vec k) (v : Form k) : Mat k := v.smulRight u

@[simp] theorem act (u : Vec k) (v : Form k) (w : Vec k) : dyad u v w = v w • u := rfl

@[simp] theorem tr_dyad (u : Vec k) (v : Form k) : tr (dyad u v) = v u :=
  LinearMap.trace_smulRight v u

theorem test (B : Mat k) (u : Vec k) (v : Form k) :
    tr (B * dyad u v) = v (B u) := by
  have he : B * dyad u v = dyad (B u) v := by
    apply LinearMap.ext
    intro x
    rw [mul_apply_eq_comp,act,map_smul,act]
  rw [he,tr_dyad]

theorem detected {w : Vec k} (h : w ≠ 0) : ∃ v : Form k, v w = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact ⟨LinearMap.proj i,(bit_cases (w i)).resolve_left hi⟩

theorem rank_id (k : ℕ) : rank (1 : Mat k) = k := by
  rw [rank,show LinearMap.range (1 : Mat k) = ⊤ from LinearMap.range_id]
  simp [Vec]

theorem rank_zero (B : Mat k) : rank B = 0 ↔ B = 0 := by
  rw [rank,Submodule.finrank_eq_zero,LinearMap.range_eq_bot]

theorem rank_dyad {u : Vec k} {v : Form k} (hu : u ≠ 0) (hv : v ≠ 0) :
    rank (dyad u v) = 1 := by
  have h : LinearMap.range (dyad u v) = Submodule.span Bit {u} := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨v x,rfl⟩
    · apply Submodule.span_le.mpr
      rintro x (rfl : x = u)
      obtain ⟨z,hz⟩ := not_forall.mp (show ¬∀ z, v z = 0 from fun h => hv (LinearMap.ext h))
      exact ⟨z,by rw [act,(bit_cases _).resolve_left hz,one_smul]⟩
  rw [rank,h,finrank_span_singleton hu]

theorem split_one {B : Mat k} (h : rank B = 1) :
    ∃ (u : Vec k) (v : Form k), u ≠ 0 ∧ v ≠ 0 ∧ B = dyad u v := by
  have hb : B ≠ 0 := fun e => by simp [(rank_zero B).mpr e] at h
  obtain ⟨z,hz⟩ := not_forall.mp (show ¬∀ z, B z = 0 from fun h => hb (LinearMap.ext h))
  obtain ⟨v,hv⟩ := detected hz
  refine ⟨B z,v.comp B,hz,fun e => ?_,?_⟩
  · have h' : (v.comp B) z = 1 := hv
    rw [e,LinearMap.zero_apply] at h'
    exact zero_ne_one h'
  · let w : LinearMap.range B := ⟨B z,z,rfl⟩
    have hw : w ≠ 0 := fun e => hz (congrArg Subtype.val e)
    apply LinearMap.ext
    intro x
    obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_ne_zero' w hw).mp h ⟨B x,x,rfl⟩
    have he : a • B z = B x := congrArg Subtype.val ha
    rw [act,LinearMap.comp_apply,←he,map_smul,hv,smul_eq_mul,mul_one]

/-- Only the first dyad needs a nonzero hypothesis, since the other equals it. -/
theorem dyad_unique {u u' : Vec k} {v v' : Form k} (hu : u ≠ 0) (hv : v ≠ 0)
    (e : dyad u v = dyad u' v') : u = u' ∧ v = v' := by
  have he (w : Vec k) : v w • u = v' w • u' := DFunLike.congr_fun e w
  obtain ⟨z,hz⟩ := not_forall.mp (show ¬∀ z, v z = 0 from fun h => hv (LinearMap.ext h))
  have hu' : u = u' := by
    have h := he z
    rw [(bit_cases _).resolve_left hz,one_smul] at h
    rcases bit_cases (v' z) with h'|h'
    · rw [h',zero_smul] at h
      exact (hu h).elim
    · rwa [h',one_smul] at h
  subst u'
  refine ⟨rfl,LinearMap.ext fun w => ?_⟩
  exact smul_left_injective Bit hu (he w)

end LocalHilbert
