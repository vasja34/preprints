module

public import FlagResolution.IntegralTable

/-! # Passing to the limit from below in a fixed law -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Filter Topology MeasureTheory Set

def Query.move (f : ℝ → ℝ) : Query → Query
  | .A a => .A (f a)
  | .B b => .B (f b)
  | .C c => .C (f c)
  | .CA c a => .CA (f c) (f a)
  | .CB c b => .CB (f c) (f b)
  | .AB a b => .AB (f a) (f b)
  | .T c a b => .T (f c) (f a) (f b)

theorem landed {f : ℝ → ℝ} {S : Set ℝ} (h : ∀ x, f x ∈ S) (i : Query) :
    (i.move f).onSet S := by
  cases i <;> simp [Query.move,Query.onSet,h]

theorem from_below {S : Set ℝ} (d : Dense S) :
    ∃ f : ℕ → ℝ → ℝ, (∀ n x, f n x ∈ S) ∧
    ∀ x, Tendsto (fun n => f n x) atTop (𝓝[<] x) := by
  have t (n : ℕ) (x : ℝ) := d.exists_between
    (show x-1/((n:ℝ)+1)<x by exact sub_lt_self _ (by positivity))
  choose f s l using t
  refine ⟨f,s,fun x => tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (l n x).2⟩⟩
  have u := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub x
  rw [sub_zero] at u
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le u tendsto_const_nhds
    (fun n => (l n x).1.le) (fun n => (l n x).2.le)

variable {f : ℕ → ℝ → ℝ} (e : ∀ x, Tendsto (fun n => f n x) atTop (𝓝[<] x))
include e

theorem settled {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (u : Flag K V) (x : ℝ) :
    ∀ᶠ n in atTop, u.atCut (f n x) = u.atCut x := by
  obtain ⟨y,l,t⟩ := u.left x
  filter_upwards [(e x).eventually (Ioo_mem_nhdsLT l)] with n hn
  exact (u.desc hn.1.le).trans_eq t |>.antisymm (u.desc hn.2.le)

theorem eventually_read (w : Draw) (i : Query) :
    ∀ᶠ n in atTop, w.read (i.move (f n)) = w.read i := by
  have a : ∀ᶠ n in atTop, w.cut (i.move (f n)) = w.cut i := by
    cases i with
    | A x => exact settled e w.A x
    | B x => exact settled e w.B x
    | C x => exact settled e w.C x
    | AB a b =>
      filter_upwards [settled e w.A a,settled e w.B b] with n u v
      rw [Query.move,Draw.cut,u,v,Draw.cut]
    | CA c a =>
      filter_upwards [settled e w.C c,settled e w.A a] with n u v
      rw [Query.move,Draw.cut,u,v,Draw.cut]
    | CB c b =>
      filter_upwards [settled e w.C c,settled e w.B b] with n u v
      rw [Query.move,Draw.cut,u,v,Draw.cut]
    | T c a b =>
      filter_upwards [settled e w.C c,settled e w.A a,settled e w.B b] with n u v r
      rw [Query.move,Draw.cut,u,v,r,Draw.cut]
  filter_upwards [a] with n h
  exact congrArg (fun V : Submodule w.K w.V => ((Module.finrank w.K V:ℤ):ℝ)/w.dim) h

theorem mean_limit (P : Law) (i : Query) :
    Tendsto (fun n => P.mean (i.move (f n))) atTop (𝓝 (P.mean i)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun _ => (P.records _).aestronglyMeasurable) (integrable_const _)
  · intro n
    filter_upwards with w
    have u := (P.run w).bounded (i.move (f n))
    rw [Real.norm_eq_abs,abs_of_nonneg u.1]
    exact u.2
  filter_upwards with w
  exact tendsto_const_nhds.congr' ((eventually_read e _ i).mono fun _ t => t.symm)

end FlagResolution
