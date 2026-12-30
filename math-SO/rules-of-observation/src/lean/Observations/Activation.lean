import Observations.Boundary

/-! Joint onset under restricted additions, and the return action on
the observed classes as distinct from joining two observed objects. -/
namespace Observations
variable {α : Type} {M : Menu α} {P : α → Prop} {m t : Nat} {x y : Obj α}

theorem ready_at (hm : 2 ≤ m) (hx : x.level = m) (hy : y.level = m)
    (u : ¬State M x.side y.side) (d : m+2 ≤ 2^t) (h : Reach M P x) :
    Separates M m P (m+2) t x y := by
  obtain ⟨w,v,f⟩ := h
  obtain ⟨q,a,b⟩ := singleton_test hm d M v
  exact ⟨q,a,(b x hx).mpr f,fun l => u ((home_test f).mp ((b y hy).mp l))⟩

theorem restricted_depth (hm : 2 ≤ m) (hx : x.level = m) (hy : y.level = m)
    (u : ¬State M x.side y.side) :
    Separates M m P (m+2) t x y ↔ m+2 ≤ 2^t ∧ (Reach M P x ∨ Reach M P y) := by
  constructor
  · intro h
    have g := price_necessary h (by omega)
    rw [hx] at g
    exact ⟨((threshold_cut hm).mp g).2,(restricted hm hx hy u).mp ⟨t,h⟩⟩
  · rintro ⟨d,a|a⟩
    · exact ready_at hm hx hy u d a
    exact reverse_question (ready_at hm hy hx (fun f => u f.back) d a)

theorem active_record (hm : 2 ≤ m) (hx : x.level = m) (hy : y.level = m) :
    Agree M M m (m+2) x y ↔ State M x.side y.side := by
  rw [first_profile hm]
  refine ⟨?_,fun h => .inr ⟨by omega,by omega,h,fun l => by omega⟩⟩
  rintro (⟨_,_⟩|⟨_,_,p,_⟩)
  · omega
  exact p

theorem action (hm : 2 ≤ m) (M : Menu α) (u v : List α) :
    (∀ x : Obj α, x.level = m →
      Agree M M m (m+2) (shift x 0 u) (shift x 0 v)) ↔ State M u v := by
  constructor
  · intro h
    let z : Obj α := markers m (by omega)
    exact (active_record hm rfl rfl).mp (h z rfl)
  intro e x b
  exact (active_record (x:=shift x 0 u) (y:=shift x 0 v) hm b b).mpr (before_word x.side e)

theorem joins_hide (hm : 2 ≤ m) {a b : Obj α} (M : Menu α)
    (hx : x.level = m) (hy : y.level = m) (ha : a.level = m) (hb : b.level = m) :
    Agree M M m (m+2) (plus x a) (plus y b) := by
  exact (first_profile hm).mpr (.inl ⟨by dsimp [plus]; omega,by dsimp [plus]; omega⟩)

theorem joins_recover (hm : 2 ≤ m) {a b : Obj α}
    (hx : x.level = m) (hy : y.level = m) (ha : a.level = m) (hb : b.level = m)
    {k : Nat} : Separates M m AnySide k t (plus x a) (plus y b) ↔
    ¬State M (x.side ++ a.side) (y.side ++ b.side) ∧ Feasible m (2*m) k t := by
  rw [all_pairs (by omega) (by dsimp [plus]; omega) (by dsimp [plus]; omega),
    show (plus x a).level = 2*m by dsimp [plus]; omega]
  rfl

end Observations
