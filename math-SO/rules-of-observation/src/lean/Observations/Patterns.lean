import Observations.MarkedPacking

/-! Separate the three extensional statements on a fixed active level.
These are formulas on the whole level, not a family indexed by inputs. -/
namespace Observations.Examples

def Expresses (m c k t : Nat) (R : Int → Prop) :=
  ∃ q, Allowed AnySide k t q ∧ ∀ x : Obj Bool, x.level = c →
    (Yes first m q x ↔ R (balance x.side))

def TwoBits (R : Int → Prop) :=
  ∃ n : Int, 0 < n ∧ ∀ a b, Ends n a b → (R a ↔ R b)

def OneBit (R : Int → Prop) :=
  ∃ n : Int, 0 < n ∧ ∀ a b, Far n a → Far n b → (R a ↔ R b)

def Uniform (R : Int → Prop) := ∀ a b, R a ↔ R b

variable {m c k t : Nat} {R S : Int → Prop}

theorem at_excess (hc : 0 < c) (a : Int) :
    ∃ x : Obj Bool, x.level = c ∧ balance x.side = a :=
  ⟨atLevel c hc (displayWord a 0),rfl,(word_exact a (Int.le_refl _)).1⟩

theorem two_bits (hc : m ≤ c) (hp : 0 < c) (u : Expresses m c k t R) : TwoBits R := by
  obtain ⟨q,_,e⟩ := u
  refine ⟨cutoff q,cutoff_pos q,?_⟩
  intro a b z
  obtain ⟨x,f,w⟩ := at_excess hp a
  obtain ⟨y,g,h⟩ := at_excess hp b
  rw [← w,← h] at z ⊢
  exact (e x f).symm.trans ((tails hc q f g z).trans (e y g))

theorem one_bit (hp : 0 < c) (u : Expresses m c k t R) (n : ¬Fee m c k t) : OneBit R := by
  obtain ⟨q,p,e⟩ := u
  obtain ⟨l,f,g⟩ := flat_below p m
  refine ⟨l,f,?_⟩
  intro a b d s
  obtain ⟨x,h,w⟩ := at_excess hp a
  obtain ⟨y,i,v⟩ := at_excess hp b
  rw [← w] at d ⊢
  rw [← v] at s ⊢
  exact (e x h).symm.trans ((g (h.symm ▸ n) (h.trans i.symm) d s).trans (e y i))

theorem no_cut (hp : 0 < c) (u : Expresses m c k t R) (n : ¬Feasible m c k t) :
    Uniform R := by
  obtain ⟨q,p,e⟩ := u
  intro a b
  obtain ⟨x,h,w⟩ := at_excess hp a
  obtain ⟨y,i,v⟩ := at_excess hp b
  rw [← w,← v,← e _ h,← e _ i]
  exact ⟨fun z => Classical.byContradiction fun g => n (h ▸ extract p (h.trans i.symm) z g),
    fun z => Classical.byContradiction fun g => n (i ▸ extract p (i.trans h.symm) z g)⟩

theorem express_change (u : Expresses m c k t R) (d : ∀ a, R a ↔ S a) :
    Expresses m c k t S := by
  obtain ⟨q,p,e⟩ := u
  exact ⟨q,p,fun x h => (e x h).trans (d _)⟩

theorem express_join (u : Expresses m c k t R) (v : Expresses m c k t S) :
    Expresses m c k t (fun a => R a ∨ S a) := by
  obtain ⟨q,p,e⟩ := u
  obtain ⟨r,f,g⟩ := v
  exact ⟨_,either_admit p f,fun x h => either_read.trans (or_congr (e x h) (g x h))⟩

theorem express_neg (u : Expresses m c k t R) : Expresses m c k t (fun a => ¬R a) := by
  obtain ⟨q,p,e⟩ := u
  exact ⟨_,.neg p,fun x h => not_congr (e x h)⟩

theorem uniform_test (l : 0 < k) (g : Uniform R) : Expresses m c k t R := by
  have p : Allowed (AnySide (α:=Bool)) k t .top := .raise .top l (Nat.zero_le _)
  by_cases z : R 0
  · exact ⟨_,p,fun _ _ => ⟨fun _ => (g _ _).mp z,fun _ => trivial⟩⟩
  exact ⟨_,.neg p,fun _ _ => ⟨fun h => False.elim (h trivial),
    fun a _ => z ((g _ _).mp a)⟩⟩

theorem express_when (l : 0 < k) (u : Expresses m c k t R) (p : Prop) :
    Expresses m c k t (fun a => p ∧ R a) := by
  by_cases h : p
  · exact express_change u (fun a => ⟨fun z => ⟨h,z⟩,And.right⟩)
  exact uniform_test l (fun _ _ => ⟨fun z => False.elim (h z.1),fun z => False.elim (h z.1)⟩)

theorem buy_point (hm : 2 ≤ m) (hc : m ≤ c) (p : Feasible m c k t) (i : Int) :
    Expresses m c k t (fun a => a=i) := by
  obtain ⟨u,g⟩ := pack p (by omega)
  let w := displayWord (-i) 0
  have z : balance w = -i := (word_exact _ (Int.le_refl _)).1
  refine ⟨_,.move 0 w (fun _ _ => trivial) (compile_allowed g _),?_⟩
  intro x e
  have f := moved_home first (x:=x) (by omega : 0 < m) (e.symm ▸ g) (by omega) w
  rw [f,Home,balance_iff,balance_add,z,show balance [] = 0 by rfl]
  omega

theorem buy_threshold (hm : 2 ≤ m) (hc : m ≤ c) (p : Fee m c k t) (i : Int) :
    Expresses m c k t (fun a => i ≤ a) := by
  obtain ⟨q,g,l⟩ := buy_ray hm hc p
  let w := displayWord (-i) 0
  have z : balance w = -i := (word_exact _ (Int.le_refl _)).1
  refine ⟨_,.move 0 w (fun _ _ => trivial) g,?_⟩
  intro x e
  change Yes first m q (shift x 0 w) ↔ _
  rw [crest_read l hc (shift x 0 w) e]
  simp only [shift,balance_add,z]
  omega

end Observations.Examples
