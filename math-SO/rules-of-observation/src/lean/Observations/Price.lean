import Observations.Necessity
import Observations.Blocks
import Observations.Search

/-! The matching question and the equivalence of distinguishability,
feasible cuts and the output of the search. -/
namespace Observations

variable {α : Type}

def compile {α : Type} : Tree → Query α
  | .leaf i => block i
  | .fork l r => .parts (compile l) (compile r)

variable {M : Menu α} {P : α → Prop} {m c t k : Nat} {tr : Tree}
variable {x y : Obj α}

theorem compile_allowed (p : Plan m c k t tr) (P : α → Prop) :
    Allowed P k t (compile tr) := by
  induction p with
  | leaf h _ l b =>
    exact .raise (block_budget P h ((slots_le h).mpr b)) l (Nat.le_refl _)
  | fork _ _ e i j => exact .raise (.parts i j) e (Nat.le_refl _)

theorem compile_read (p : Plan m c k t tr) (M : Menu α) (x : Obj α) :
    Yes M m (compile tr) x ↔ Spells M m c x := by
  induction p generalizing x with
  | leaf h u _ _ => exact block_read M h u x
  | fork a b _ i j => exact parts_length (plan_pos a) (plan_pos b) i j x

theorem moved_home (M : Menu α) (hm : 0 < m) (p : Plan m x.level k t tr)
    (hx : m ≤ x.level) (w : List α) :
    Yes M m (.move 0 w (compile tr)) x ↔ Home M (x.side ++ w) :=
  (compile_read p M (shift x 0 w)).trans
    (at_home (x:=shift x 0 w) hm hx)

theorem use_tree (hm : 0 < m) (p : Plan m x.level k t tr)
    (hx : m ≤ x.level) (e : x.level = y.level) (u : ¬State M x.side y.side)
    {w : List α} (permit : ∀ a ∈ w, P a) (home : Home M (x.side ++ w)) :
    Separates M m P k t x y := by
  refine ⟨_,.move 0 w permit (compile_allowed p P),(moved_home M hm p hx w).mpr home,?_⟩
  rw [e] at p
  exact fun h => u ((home_test home).mp ((moved_home M hm p (by omega) w).mp h))

theorem price (hm : 0 < m) (hx : m ≤ x.level) (e : x.level = y.level)
    (u : ¬ State M x.side y.side) :
    Separates M m AnySide k t x y ↔ Feasible m x.level k t := by
  refine ⟨fun h => price_necessary h e,fun f => ?_⟩
  obtain ⟨_,p⟩ := pack f (by omega)
  obtain ⟨w,r⟩ := undo_word M x.side
  exact use_tree hm p hx e u (w:=w) (fun _ _ => trivial) r

theorem decide_price (hm : 0 < m) (hx : m ≤ x.level) (e : x.level = y.level)
    (u : ¬ State M x.side y.side) :
    Separates M m AnySide k t x y ↔ search m t x.level k ≠ none :=
  (price hm hx e u).trans (search_iff (by omega)).symm

theorem all_pairs (hm : 0 < m) (hx : m ≤ x.level) (e : x.level = y.level) :
    Separates M m AnySide k t x y ↔ ¬State M x.side y.side ∧ Feasible m x.level k t :=
  ⟨fun s => ⟨fun a => genuine_difference s ((high_iff hx).mpr ⟨e,a⟩),price_necessary s e⟩,
   fun ⟨u,f⟩ => (price hm hx e u).mpr f⟩

theorem query_bound (hm : 0 < m) (active : m ≤ c)
    (p : search m t c k = some tr) (M : Menu α) (w : List α) :
    Allowed AnySide k t (.move 0 w (compile tr)) ∧
    ∀ z : Obj α, z.level = c →
     (Yes M m (.move 0 w (compile tr)) z ↔ Home M (z.side ++ w)) := by
  have pt := search_sound p
  refine ⟨.move _ _ (fun _ _ => trivial) (compile_allowed pt _),?_⟩
  intro z eq
  subst c
  exact moved_home M hm pt active w

end Observations
