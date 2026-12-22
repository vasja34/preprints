module

public import UnaryHeights.Rebuilding.Directions

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000
namespace Base
variable (b : Base) {i k m : Type} [Fintype i] [Fintype k] [Fintype m]

variable {X : b.SubU i} {a : Matrix k i ℤ} {D : b.T.Sub k}

theorem read_towards (x : b.Push X) (e : b.View a X) (d : D ∈ b.T.C k) :
    b.cost X ((b.sect D).comap (b.op a)) = b.T.rel (b.project a X) D := by
  rw [← b.test_cost a x d,← b.show_project e,b.old_cost (b.project_mem _ _) d]

theorem read_from (e : b.View a X) (d : D ∈ b.T.C k) :
    b.cost ((b.sect D).comap (b.op a)) X ≤ b.T.rel D (b.project a X) := by
  have y := b.pure (X:=b.sect D) ⟨_,d,rfl⟩
  have z := b.backward a y
  calc
    _ = b.cost (((b.sect D).comap (b.op a)).map (b.op a)) (b.sect (b.project a X)) := by
      rw [b.test_cost _ z (b.project_mem a X),b.show_back e]
    _ ≤ b.cost (b.sect D) (b.sect (b.project a X)) :=
      b.mono (b.forward a z) y (Submodule.map_comap_le _ _) _
    _ = _ := b.old_cost d (b.project_mem _ _)

theorem charts (A : ℕ → b.linear.Sub i)
    (u : ∀ n, b.cost (A n).val (A 0).val ≠ ∞)
    (v : ∀ n, b.cost (A 0).val (A n).val ≠ ∞) :
    ∃ (k : Type) (_ : Fintype k) (a : Matrix k i ℤ), ∀ n, b.View a (A n).val := by
  obtain ⟨m,g,t,S,s,e⟩ := b.normal (b.form (A 0))
  exact ⟨m,g,t,fun n => b.common t (b.form (A n)) s (by rw [e];exact u n) (by rw [e];exact v n)⟩

theorem up (A : ℕ → b.linear.Sub i) (h : Monotone A)
    (f : (⨆ n, b.cost (A n).val (A 0).val) ≠ ∞) :
    ∃ L : b.linear.Sub i, (∀ n, b.cost (A n).val L.val = 0) ∧
      Tendsto (fun n => b.cost L.val (A n).val) atTop (𝓝 0) := by
  obtain ⟨k,_,t,e⟩ := b.charts A (fun n => ne_top_of_le_ne_top f
    (le_iSup (fun m => b.cost (A m).val (A 0).val) n)) (fun n => by
      rw [b.vanish (b.form _) (b.form _) (h (Nat.zero_le n))];exact ENNReal.zero_ne_top)
  let C := fun n => b.project t (A n).val
  have a : Monotone C := fun m n l => (b.ordered (e m) (e n)).mpr (h l)
  have g : (⨆ n, b.T.rel (C n) (C 0)) ≠ ∞ := by
    rw [show (⨆ n, b.T.rel (C n) (C 0)) = _ from
      iSup_congr (fun n => (b.oriented (b.form _) (e n) (e 0)).symm)]
    exact f
  obtain ⟨D,d,l,r⟩ := b.closed_up C (fun _ => b.project_mem _ _) a g
  let L := b.pack _ (b.backward t (b.pure (X:=b.sect D) ⟨_,d,rfl⟩))
  refine ⟨L,fun n => (b.read_towards (b.form _) (e n) d).trans (b.T.rel_eq_zero_of_le (l n)),?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r (fun _ => zero_le)
    fun n => b.read_from (e n) d

theorem down (A : ℕ → b.linear.Sub i) (h : Antitone A)
    (f : (⨆ n, b.cost (A 0).val (A n).val) ≠ ∞) :
    ∃ L : b.linear.Sub i, (∀ n, b.cost L.val (A n).val = 0) ∧
      Tendsto (fun n => b.cost (A n).val L.val) atTop (𝓝 0) := by
  obtain ⟨k,_,t,e⟩ := b.charts A (fun n => by
      rw [b.vanish (b.form _) (b.form _) (h (Nat.zero_le n))];exact ENNReal.zero_ne_top)
    (fun n => ne_top_of_le_ne_top f (le_iSup (fun m => b.cost (A 0).val (A m).val) n))
  let C := fun n => b.project t (A n).val
  have a : Antitone C := fun m n l => (b.ordered (e n) (e m)).mpr (h l)
  have g : (⨆ n, b.T.rel (C 0) (C n)) ≠ ∞ := by
    rw [show (⨆ n, b.T.rel (C 0) (C n)) = _ from
      iSup_congr (fun n => (b.oriented (b.form _) (e 0) (e n)).symm)]
    exact f
  obtain ⟨D,d,l,r⟩ := b.closed_down C (fun _ => b.project_mem _ _) a g
  let L := b.pack _ (b.backward t (b.pure (X:=b.sect D) ⟨_,d,rfl⟩))
  refine ⟨L,fun n => nonpos_iff_eq_zero.mp ((b.read_from (e n) d).trans_eq (b.T.rel_eq_zero_of_le (l n))),?_⟩
  exact r.congr (fun n => (b.read_towards (b.form _) (e n) d).symm)

def space : CompleteMeasuredSubmoduleSystem.{0} ℤ where
  toMeasuredSubmoduleSystem := b.measured
  strict := by intro i _ X Y h; exact b.strict (b.form X) (b.form Y) h
  complete := ⟨b.up,b.down⟩

end Base

end CoveredGeometry
