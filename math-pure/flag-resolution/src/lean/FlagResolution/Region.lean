module

public import FlagResolution.Promote

/-! # Attaining every permissible pair and computing the two minima -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window
open MeasureTheory

theorem proportion {a b c : ℝ} (p : a ≤ b) (q : b ≤ c) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*a+t*c = b := by
  rcases (p.trans q).eq_or_lt with eq|r
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  have x := sub_pos.mpr r
  refine ⟨(b-a)/(c-a),div_nonneg (sub_nonneg.mpr p) x.le,(div_le_one x).mpr
    (by linarith),?_⟩
  field_simp
  ring

variable {h a b : ℝ} (hp : 0 < h)

theorem dominates (hp : 0 < h) (e : feasible h a b) :
    ∃ v, floor6 h ≤ v ∧ v ≤ m₂ h ∧ frontier4 h v ≤ a ∧ 6*v ≤ b := by
  obtain ⟨l,k,w,_,_⟩ := e
  refine ⟨min (b/6) (m₂ h),le_min (by linarith) (gap_pos hp).le,min_le_right _ _,?_⟩
  unfold frontier4
  rw [min_def]
  split <;> constructor <;> linarith

theorem realize_region (K : Type) [Field K] (hp : 0 < h) (e : feasible h a b) :
    ∃ P : Law, Finite P.Ω ∧ (∀ ω, (P.run ω).scalars = ⟨K,inferInstance⟩ ∧ (P.run ω).dim ≤ 8) ∧
      fit h P ∧ P.tail 4 = a ∧ P.tail 6 = b := by
  obtain ⟨v,l,t,g,r⟩ := dominates hp e
  obtain ⟨_,_,_,ba,au⟩ := e
  obtain ⟨d,de,da,db,u,_⟩ := portfolio K hp l t
  have z (j : d.Index) : Deck.allowed (d.draw j) := by
    unfold Deck.allowed
    have := u j
    omega
  obtain ⟨i,p,q,one⟩ := proportion (da.trans_le g) au
  let f := d.split (by decide : 2 ≤ 4) p q
  have fa : f.cost 4 = a := (d.after2 p q z).1.trans (by linarith)
  have fb : f.cost 6 ≤ b := (d.after2 p q z).2.trans_le (db.trans_le r)
  have fe : f.right h := d.kept _ p q de
  obtain ⟨j,w,y,two⟩ := proportion fb (ba.trans_eq fa.symm)
  let m := f.split (by decide : 4 ≤ 4) w y
  have x := f.after4 w y (d.shape p q z)
  exact ⟨m.model,m.finite_model,fun ω => ⟨m.field ω,m.limit ω⟩,
    m.model_fit (f.kept _ w y fe),(m.model_cost 4).trans (x.1.trans fa),
    (m.model_cost 6).trans (x.2.trans two)⟩

theorem region (hp : 0 < h) :
    (∃ P : Law, fit h P ∧ P.tail 4 = a ∧ P.tail 6 = b) ↔ feasible h a b := by
  constructor
  · rintro ⟨P,e,rfl,rfl⟩
    exact necessary hp e
  intro e
  obtain ⟨P,_,_,f,g⟩ := realize_region ℚ hp e
  exact ⟨P,f,g⟩

theorem sharp (hp : 0 < h) :
    IsLeast {b | ∃ P : Law, fit h P ∧ P.tail 6 = b} (6*floor6 h) ∧
    IsLeast {b | ∃ P : Law, fit h P ∧ (∀ᵐ ω ∂P.μ, minimal h (P.run ω)) ∧ P.tail 6 = b}
      (6*m₂ h) := by
  obtain ⟨P,_,_,e,_,u,_⟩ := attained ℚ hp le_rfl (gap_pos hp).le
  obtain ⟨G,_,_,f,_,v,m⟩ := attained ℚ hp (gap_pos hp).le le_rfl
  refine ⟨⟨⟨P,e,u⟩,?_⟩,⟨⟨G,f,m rfl,v⟩,?_⟩⟩
  · rintro _ ⟨L,z,rfl⟩
    exact (necessary hp z).1
  rintro _ ⟨L,z,d,rfl⟩
  exact minimal_bound hp z d

end FlagResolution.Window
