module

public import FlagResolution.Polynomials

/-! # From an integer codimension profile to three flags over a chosen field -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Module

/-- Counts scores strictly below each cut. Endpoints can be tied. -/
structure Spectrum (d : ℕ) where
  lost : ℝ → ℕ
  mono : Monotone lost
  le : ∀ a, lost a ≤ d
  low : ∃ a, lost a = 0
  high : ∃ a, lost a = d
  left : ∀ a, ∃ b < a, lost b = lost a

def Spectrum.frac {d : ℕ} (s : Spectrum d) (a : ℝ) : ℝ := 1 - (s.lost a:ℝ)/d

namespace Poly
open Polynomial
variable (K : Type) [Field K] (d : ℕ)

theorem az : aCut K d 0 = ⊤ := by
  ext x
  simp [aCut,mem_space,x.property]

theorem bz : bCut K d 0 = ⊤ := by
  ext x
  simp [bCut,mem_space,x.property]

theorem cz : cCut K d 0 = ⊤ := by
  ext x
  simp [cCut,mem_space,x.property]

theorem ae : aCut K d d = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  simpa [cz,bz] using joint_size K d 0 d 0

theorem be : bCut K d d = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  simpa [cz,az] using joint_size K d 0 0 d

theorem ce : cCut K d d = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  simpa [az,bz] using joint_size K d d 0 0

theorem am : Antitone (aCut K d) := by
  intro i j h x hx
  exact ⟨(pow_dvd_pow _ h).trans hx.1,hx.2⟩

theorem bm : Antitone (bCut K d) := by
  intro i j h x hx
  exact ⟨(pow_dvd_pow _ h).trans hx.1,hx.2⟩

theorem cm : Antitone (cCut K d) := by
  intro i j h x hx
  exact ⟨hx.1,degreeLT_mono (Nat.sub_le_sub_left h _) hx.2⟩

variable {K d}

def flag (s : Spectrum d) (f : ℕ → Submodule K (degreeLT K d)) (mf : Antitone f)
    (z : f 0 = ⊤) (e : f d = ⊥) : Flag K (degreeLT K d) where
  atCut a := f (s.lost a)
  desc := mf.comp_monotone s.mono
  full := by obtain ⟨a,h⟩ := s.low; exact ⟨a, by rw [h,z]⟩
  empty := by obtain ⟨a,h⟩ := s.high; exact ⟨a, by rw [h,e]⟩
  left a := by
    obtain ⟨b,l,h⟩ := s.left a
    exact ⟨b,l,congrArg f h⟩

def draw (K : Type) [Field K] (hd : 0 < d) (s : Spectrum d) : Draw where
  K := K
  V := degreeLT K d
  pos := by rw [size]; exact hd
  A := flag s _ (am K d) (az K d) (ae K d)
  B := flag s _ (bm K d) (bz K d) (be K d)
  C := flag s _ (cm K d) (cz K d) (ce K d)

variable (K : Type) [Field K] (hd : 0 < d) (s : Spectrum d)

theorem draw_dim : (draw K hd s).dim = d := size K d

def expense : Query → ℕ
  | .A a | .B a | .C a => s.lost a
  | .AB a b | .CA a b | .CB a b => s.lost a + s.lost b
  | .T c a b => s.lost c + s.lost a + s.lost b

theorem counts (i : Query) :
    (draw K hd s).count i = ((d - expense s i : ℕ) : ℤ) := by
  unfold Draw.count
  congr 1
  let rank (v : Submodule K (degreeLT K d)) := finrank K v
  have joint (k i j : ℕ) : rank (cCut K d k ⊓ (aCut K d i ⊓ bCut K d j)) =
      d - (k+i+j) := joint_size K d k i j
  cases i with
  | A a => simpa only [cz,bz,inf_top_eq,top_inf_eq,zero_add,add_zero]
      using! joint 0 (s.lost a) 0
  | B b => simpa only [cz,az,top_inf_eq,zero_add]
      using! joint 0 0 (s.lost b)
  | C c => simpa only [az,bz,inf_top_eq,add_zero]
      using! joint (s.lost c) 0 0
  | AB a b => simpa only [cz,top_inf_eq,zero_add]
      using! joint 0 (s.lost a) (s.lost b)
  | CA c a => simpa only [bz,inf_top_eq,add_zero]
      using! joint (s.lost c) (s.lost a) 0
  | CB c b => simpa only [az,top_inf_eq,add_zero]
      using! joint (s.lost c) 0 (s.lost b)
  | T c a b => exact joint_size K d _ _ _

theorem fraction (n : ℕ) :
    (0 < d) → ((d-n : ℕ) : ℝ)/d = max (1 - (n:ℝ)/d) 0 := by
  intro h
  have h' : (0:ℝ) < d := by exact_mod_cast h
  by_cases hn : n ≤ d
  · rw [Nat.cast_sub hn,max_eq_left (sub_nonneg.mpr ((div_le_one h').mpr
      (by exact_mod_cast hn))),sub_div,div_self h'.ne']
  · have a : (d:ℝ) ≤ n := by exact_mod_cast le_of_not_ge hn
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge hn),Nat.cast_zero,zero_div,
      max_eq_right (sub_nonpos.mpr ((one_le_div h').mpr a))]

theorem read (i : Query) :
    (draw K hd s).read i = clipped s.frac i := by
  rw [Draw.read,counts,draw_dim,Int.cast_natCast,fraction _ hd]
  have h' : (0:ℝ) < d := by exact_mod_cast hd
  have base (a : ℝ) : 0 ≤ 1 - (s.lost a:ℝ)/d :=
    sub_nonneg.mpr ((div_le_one h').mpr (by exact_mod_cast s.le a))
  cases i <;> simp only [expense,clipped,Spectrum.frac,max_eq_left (base _),
    Nat.cast_add,add_div] <;> congr 1 <;> ring

end Poly
end FlagResolution
