module

public import CubicLifts.Ruler
public import CubicLifts.Recover

/-! A nearest response from the two extreme projections. The second
scan needs score bounds only where it actually queries a distance. -/
@[expose] public section
namespace CubicLifts
open ComplexConjugate Finset
noncomputable section
namespace Ruler
variable {I : Type} [Fintype I]

def projection (z x : ℂ) : ℝ := (z * conj x).re

def loss (z x : ℂ) (r : ℝ) : ℝ := ‖(r : ℂ)*x-z‖^2

theorem expand (z x : ℂ) (r : ℝ) :
    loss z x r = ‖z‖^2 + r*r*‖x‖^2 - 2*r*projection z x := by
  rw [loss,norm_sub_rev,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
    Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,map_mul,Complex.conj_ofReal,mul_left_comm z,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,projection]
  ring

/-- Both angular extrema and a best score on their two copies of the ruler. -/
structure Selected (P : I → ℝ) (D : I → I → ℝ) (lo hi i j : I) : Prop where
  low : ∀ s, P lo ≤ P s
  high : ∀ s, P s ≤ P hi
  visited : i = lo ∨ i = hi
  best : ∀ s, s = lo ∨ s = hi → ∀ t, D i j ≤ D s t

theorem select [Nonempty I] (P : I → ℝ) (D : I → I → ℝ) :
    ∃ lo hi i j, Selected P D lo hi i j := by
  obtain ⟨lo,_,hl⟩ := univ.exists_min_image P univ_nonempty
  obtain ⟨hi,_,hh⟩ := univ.exists_max_image P univ_nonempty
  classical
  let S := ({lo,hi} : Finset I) ×ˢ (univ : Finset I)
  have hn : S.Nonempty := ⟨(lo,lo),by simp [S]⟩
  obtain ⟨⟨i,j⟩,hm,hb⟩ := S.exists_min_image (fun a => D a.1 a.2) hn
  refine ⟨lo,hi,i,j,fun s => hl s (mem_univ _),fun s => hh s (mem_univ _),
    by simpa [S] using hm,fun s hs t => hb (s,t) ?_⟩
  simpa [S] using hs

omit [Fintype I] in
theorem penalty {P : I → ℝ} {D : I → I → ℝ} {lo hi i j : I}
    (pick : Selected P D lo hi i j) (z : ℂ) (x : I → ℂ) (r : I → ℝ)
    (same : ∀ s t, ‖x s‖ = ‖x t‖) (bound : ∀ t, |r t| ≤ 2)
    {τ ρ : ℝ} (hp : ∀ s, |P s - projection z (x s)| ≤ τ)
    (hd : ∀ s, s = lo ∨ s = hi → ∀ t, |D s t - loss z (x s) (r t)| ≤ ρ)
    (s t : I) :
    loss z (x i) (r j) ≤ loss z (x s) (r t) + (8*τ+2*ρ) := by
  have choose : ∃ b, (b = lo ∨ b = hi) ∧ r t * P s ≤ r t * P b := by
    rcases le_total 0 (r t) with h|h
    · exact ⟨hi,Or.inr rfl,mul_le_mul_of_nonneg_left (pick.high s) h⟩
    · exact ⟨lo,Or.inl rfl,mul_le_mul_of_nonpos_left (pick.low s) h⟩
  obtain ⟨b,hb,h⟩ := choose
  have control (a : I) : |r t * (P a - projection z (x a))| ≤ 2*τ := by
    rw [abs_mul]
    exact mul_le_mul (bound t) (hp a) (abs_nonneg _) (by norm_num)
  have first : loss z (x b) (r t) ≤ loss z (x s) (r t) + 8*τ := by
    rw [expand,expand,same b s]
    linarith [(abs_le.mp (control b)).2,(abs_le.mp (control s)).1]
  linarith [pick.best b hb t,(abs_le.mp (hd i pick.visited j)).1,
    (abs_le.mp (hd b hb t)).2]

end Ruler

namespace PairOnly
open Ruler
variable {p k : ℕ} [Fact p.Prime] {a : ZMod p × ZMod p}
variable {U V : Mark k a} (H : PairOnly U V)
variable (c₀ : Lifts k a) (w z : ℂ) (hw : w^2 = U.contribution c₀ * V.contribution c₀)
variable {lo hi i j : Shift p k}
/-- In the slope chart the digit recurrence implements the inverse on
every pair of chosen indices, independently of the sample or its errors. -/
theorem read_grid (m : Level p k) (hd : U.d = (-m,1)) (s t : Shift p k) :
    recover a U.P.1 V.P.1 k m
      ((U.height c₀).val + (s.val + t.val)) ((V.height c₀).val + (s.val - t.val)) =
      (H.grid c₀ (s,t)).val := by
  let c := H.grid c₀ (s,t)
  have eq : (U.height c,V.height c) = positions (U.height c₀) (V.height c₀) (s,t) :=
    (Equiv.ofBijective _ (U.independent V H.diff)).apply_symm_apply _
  have valid (M : Mark k a) (e : M.d = (-m,1)) :
      ordinary a (-(reduce p k m),1) M.P ∧
      reduce p k (M.height c).val = phase (-(reduce p k m),1) M.P ∧
      lineDisc c.val m (M.height c).val = 0 := by
    have ho := M.ho
    have ht := (M.height c).property
    have hc := (M.point_spec c).2
    rw [e] at hc
    refine ⟨by simpa [e,pairMap] using ho,by simpa [Mark.base,e,pairMap] using ht,?_⟩
    change lineDisc c.val m (phase M.d (M.point c)) = 0
    rw [e]
    exact disc_contact hc
  obtain ⟨o₁,b₁,f₁⟩ := valid U hd
  obtain ⟨o₂,b₂,f₂⟩ := valid V (H.same.trans hd)
  have result := recover_correct U.hp c.property o₁ o₂ H.diff b₁ b₂ f₁ f₂
  rw [(Prod.mk.inj eq).1,(Prod.mk.inj eq).2] at result
  exact result


include hw in
theorem scan {P : Shift p k → ℝ} {D : Shift p k → Shift p k → ℝ}
    {τ ρ : ℝ} (pick : Selected P D lo hi i j)
    (hp : ∀ s, |P s - projection z (turn w s)| ≤ τ)
    (hd : ∀ s, s = lo ∨ s = hi → ∀ t,
      |D s t - loss z (turn w s) (tick (U.contribution c₀) w t)| ≤ ρ)
    (c : Lifts k a) :
    ‖harmonic (H.grid c₀ (i,j)).val U.d - z‖^2 ≤
      ‖harmonic c.val U.d - z‖^2 + (8*τ+2*ρ) := by
  obtain ⟨_,hb,hf⟩ := H.ruler c₀ w hw
  obtain ⟨⟨s,t⟩,rfl⟩ := (H.grid_bijective c₀).surjective c
  rw [hf,hf]
  exact penalty pick z (turn w) (tick (U.contribution c₀) w)
    (by intros; simp [turn]) hb hp hd s t

include hw in
theorem nearest
    (pick : Selected (fun s => projection z (turn w s))
      (fun s t => loss z (turn w s) (tick (U.contribution c₀) w t)) lo hi i j)
    (c : Lifts k a) :
    ‖harmonic (H.grid c₀ (i,j)).val U.d - z‖ ≤ ‖harmonic c.val U.d - z‖ := by
  have he := H.scan c₀ w z hw (τ := 0) (ρ := 0) pick
    (by intro; simp) (by intros; simp) c
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simpa using he

include H in
theorem margin {c out : Lifts k a} {γ E : ℝ}
    (hg : 0 < γ) (noise : ‖harmonic c.val U.d-z‖ ≤ separation U V / 2 - γ)
    (budget : E < 2 * separation U V * γ)
    (quality : ‖harmonic out.val U.d-z‖^2 ≤ ‖harmonic c.val U.d-z‖^2 + E) :
    out = c := by
  by_contra ne
  have tri := norm_sub_le (harmonic out.val U.d-z) (harmonic c.val U.d-z)
  rw [sub_sub_sub_cancel_right] at tri
  have gap := (H.least_distance.1 out c ne).trans tri
  have hp := H.positive
  have lower : separation U V - ‖harmonic c.val U.d-z‖ ≤ ‖harmonic out.val U.d-z‖ := by
    linarith
  have hsq := (sq_le_sq₀ (by linarith : 0 ≤ separation U V - ‖harmonic c.val U.d-z‖)
    (norm_nonneg (harmonic out.val U.d-z))).mpr lower
  nlinarith [mul_le_mul_of_nonneg_left noise hp.le]

end PairOnly
end
end CubicLifts
