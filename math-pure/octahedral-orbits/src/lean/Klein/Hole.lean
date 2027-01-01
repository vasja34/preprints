import Klein.Action

/-!
A necessary pattern for failure at three. The pattern need not by itself
rule out a fifth witness extending the four chosen requests.
-/
namespace Klein
universe u v w
variable {G : Type u} {X : Type v} [Group G] [MulAction G X]

structure Hole (G : Type u) (X : Type v) [Group G] [MulAction G X] where
  g : Fin 4 → G
  x : Fin 4 → X
  y : Fin 4 → X
  hit : ∀ i j, i ≠ j → g i • x j = y j
  miss : ∀ i, g i • x i ≠ y i

theorem hole_of_failure (bad : ¬RCLe G X 3) : Nonempty (Hole G X) := by
  rw [rc_iff_sufficient] at bad
  have n : ¬ Interpolates (Step (G:=G) (X:=X)) 3 := fun h => bad h.sufficient
  unfold Interpolates at n
  push Not at n
  obtain ⟨g,hg⟩ := n
  choose p hp hn using fun i => hg (g i)
  have hit (i j : Fin 4) (h : i ≠ j) : Step (g i) (p j) := by
    obtain ⟨k,hk⟩ := hp j
    exact hk i (by intro he; exact hn j (hk j (fun f => h (he.trans f.symm))))
  exact ⟨⟨g,fun i => (p i).1,fun i => (p i).2,hit,hn⟩⟩

namespace Hole

variable (w : Hole G X)

theorem g_inj : Function.Injective w.g := by
  intro i j eq
  by_contra ne
  exact w.miss j (eq ▸ w.hit i j ne : w.g j • w.x j = w.y j)

theorem spare (i j : Fin 4) : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
  revert i j
  decide

theorem outside (i j : Fin 4) :
    ∃ k l : Fin 4, k ≠ l ∧ i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l := by
  revert i j
  decide

theorem x_inj : Function.Injective w.x := by
  intro i j e
  by_contra ne
  obtain ⟨k,ki,kj⟩ := spare i j
  have f : w.y i = w.y j := by rw [← w.hit k i ki, ← w.hit k j kj, e]
  exact w.miss i (by rw [e,f,w.hit i j ne])

theorem y_inj : Function.Injective w.y := by
  intro i j e
  apply w.x_inj
  obtain ⟨k,ki,kj⟩ := spare i j
  exact MulAction.injective (w.g k) (by dsimp only; rw [w.hit k i ki,w.hit k j kj,e])

theorem two_matches (i j : Fin 4) : ∃ x z : X, x ≠ z ∧ w.g i • x = w.g j • x ∧
    w.g i • z = w.g j • z := by
  obtain ⟨k,l,kl,ik,jk,il,jl⟩ := outside i j
  exact ⟨_,_, w.x_inj.ne kl,(w.hit i k ik).trans (w.hit j k jk).symm,
    (w.hit i l il).trans (w.hit j l jl).symm⟩
end Hole

def TwoRigid (G : Type u) (X : Type v) [Group G] [MulAction G X] :=
  ∀ ⦃a b : G⦄ ⦃x z : X⦄, x ≠ z → a • x = b • x → a • z = b • z → a = b

theorem upper_of_layers {C : Type w} [Fintype C] (col : G → C)
    (small : Fintype.card C ≤ 3)
    (rigid : ∀ ⦃a b : G⦄ ⦃x z : X⦄, col a = col b → x ≠ z →
      a • x = b • x → a • z = b • z → a = b) : RCLe G X 3 := by
  by_contra bad
  obtain ⟨w⟩ := hole_of_failure bad
  have inj : Function.Injective (fun i => col (w.g i)) := by
    intro i j e
    obtain ⟨x,z,xz,mx,mz⟩ := w.two_matches i j
    exact w.g_inj (rigid e xz mx mz)
  have le := le_trans (Fintype.card_le_of_injective _ inj) small
  simp at le

theorem TwoRigid.upper (h : TwoRigid G X) : RCLe G X 3 :=
  upper_of_layers (fun _ => ()) (by decide) (fun _ _ _ _ _ ne f s => h ne f s)

end Klein
