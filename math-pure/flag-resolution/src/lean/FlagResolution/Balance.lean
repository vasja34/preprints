module

public import FlagResolution.Reflection

/-! # Equal dimensions and the three disjoint mixed intersections -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window
open MeasureTheory Module

def deep (h : ℝ) := Query.T (-h) (-h) (-h)
def cornerA (h : ℝ) := Query.T (-h) 0 (-h)
def cornerB (h : ℝ) := Query.T (-h) (-h) 0
def cornerC (h : ℝ) := Query.T 0 (-h) (-h)

structure Balanced (h : ℝ) (w : Draw) : Prop where
  a : w.read (.A 0) = 1/2
  b : w.read (.B 0) = 1/2
  c : w.read (.C 0) = 1/2
  ab : w.read (.AB 0 0) = 0
  ca : w.read (.CA 0 0) = 0
  cb : w.read (.CB 0 0) = 0
  an : w.read (.A (-h)) = w.read (.C (-h))
  bn : w.read (.B (-h)) = w.read (.C (-h))

variable {P : Law} {h : ℝ}

theorem balance (e : fit h P) : ∀ᵐ ω ∂P.μ, Balanced h (P.run ω) := by
  have z : (0:ℝ) ∈ window h := by simp [window]
  have s : -0 ∈ window h := by simpa
  have m : -h ∈ window h := by simp [window]
  have p : h ∈ window h := by simp [window]
  have t : - -h ∈ window h := by simpa
  filter_upwards [ca e z s,cb e z s,ab e z s,ca e p m,cb e p m,cb e m t,ab e m t]
    with w i j k l u v a
  simp only [neg_zero,neg_neg] at i j k a v
  exact ⟨by linarith,by linarith,by linarith,k.2,i.2,j.2,by linarith,by linarith⟩

theorem rank_overlap (w : Draw) {u v q p : Query}
    (l : w.cut u ≤ w.cut q) (r : w.cut v ≤ w.cut q) (b : w.cut u ⊓ w.cut v ≤ w.cut p)
    (t : w.read p = 0) : w.read u + w.read v ≤ w.read q := by
  simp only [Draw.read,Draw.count,Int.cast_natCast] at t ⊢
  have e := (div_eq_zero_iff.mp t).resolve_right w.dim_pos.ne'
  have z : finrank w.K (w.cut p) = 0 := by exact_mod_cast e
  have g := Submodule.finrank_mono (sup_le l r)
  have i := Submodule.finrank_mono b
  have y := (w.cut u).finrank_sup_add_finrank_inf_eq (w.cut v)
  rw [← add_div,div_le_div_iff_of_pos_right w.dim_pos]
  exact_mod_cast (by omega : finrank w.K (w.cut u) + finrank w.K (w.cut v) ≤
    finrank w.K (w.cut q))

theorem disjoint_inside {w : Draw} (e : Balanced h w) (p : 0 < h) :
    2*(w.read (cornerA h)+w.read (cornerB h)+w.read (cornerC h)) ≤ 3*w.read (deep h) := by
  have x : w.cut (cornerA h) ≤ w.cut (deep h) :=
    inf_le_inf le_rfl (inf_le_inf (w.A.desc (neg_nonpos.mpr p.le)) le_rfl)
  have y : w.cut (cornerB h) ≤ w.cut (deep h) :=
    inf_le_inf le_rfl (inf_le_inf le_rfl (w.B.desc (neg_nonpos.mpr p.le)))
  have z : w.cut (cornerC h) ≤ w.cut (deep h) :=
    inf_le_inf (w.C.desc (neg_nonpos.mpr p.le)) le_rfl
  have a : w.cut (cornerA h) ≤ w.A.atCut 0 := inf_le_right.trans inf_le_left
  have b : w.cut (cornerB h) ≤ w.B.atCut 0 := inf_le_right.trans inf_le_right
  have c : w.cut (cornerC h) ≤ w.C.atCut 0 := inf_le_left
  linarith [rank_overlap w (p := .AB 0 0) x y (inf_le_inf a b) e.ab,
    rank_overlap w (p := .CA 0 0) z x (inf_le_inf c a) e.ca,rank_overlap w (p := .CB 0 0) z y (inf_le_inf c b) e.cb]

end FlagResolution.Window
