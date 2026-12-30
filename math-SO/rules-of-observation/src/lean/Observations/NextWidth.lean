import Observations.Generated

/-! Sharp at the stated depth, including the smallest threshold. -/
namespace Observations
variable {α : Type} {m t : Nat} {P : α → Prop}
variable {R : List α → Prop} {M : Menu α}

def Wider (M : Menu α) (m : Nat) (P : α → Prop) (t : Nat) (R : List α → Prop) :=
  ∃ q, Allowed P (m+3) t q ∧ ∀ x : Obj α, x.level = m → (Yes M m q x ↔ R x.side)

theorem shallow (h : 2^t ≤ m+2) :
    Wider M m P t R ↔ Recognizes M m P t R := by
  simp only [Wider,Recognizes,no_extra_depth h]

theorem realize_gen (hm : 2 ≤ m) (d : m+3 ≤ 2^t) (g : Generated M P R) :
    Wider M m P t R := by
  induction g with
  | top => exact ⟨.top,.raise .top (by omega) (Nat.zero_le _),fun _ _ => Iff.rfl⟩
  | base =>
    have p := balanced_plan hm (by omega : m+2 ≤ 2^t)
    refine ⟨_,.raise (compile_allowed p P) (by omega) (Nat.le_refl _),?_⟩
    intro x e
    rw [reads_balanced M hm,← e]
    exact at_home (by omega) (Nat.le_refl _)
  | close =>
    cases t with
    | zero => rw [Nat.pow_zero] at d; omega
    | succ s => exact ⟨_,cap_budget P d,fun _ e => cap_read hm d e⟩
  | neg _ i =>
    obtain ⟨q,p,e⟩ := i
    exact ⟨_,.neg p,fun x l => not_congr (e x l)⟩
  | both _ _ i j =>
    obtain ⟨q,p,e⟩ := i
    obtain ⟨r,g,f⟩ := j
    exact ⟨_,.both p g,fun x l => and_congr (e x l) (f x l)⟩
  | @shiftBy w _ e _ i =>
    obtain ⟨q,p,g⟩ := i
    exact ⟨_,.move 0 w e p,fun x l => g (shift x 0 w) l⟩
  | change _ f i =>
    obtain ⟨q,p,z⟩ := i
    exact ⟨q,p,fun x l => (z x l).trans (f x.side)⟩

theorem next_width (hm : 2 ≤ m) (d : m+3 ≤ 2^t) :
    Wider M m P t R ↔ Generated M P R := by
  refine ⟨?_,realize_gen hm d⟩
  rintro ⟨q,a,h⟩
  exact .change (generated_at hm a (Nat.le_refl _) M m (Nat.le_refl _))
    fun u => h (atLevel m (by omega) u) rfl

end Observations
