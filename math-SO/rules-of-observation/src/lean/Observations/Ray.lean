import Observations.MissingB

/-! Each accepting object uses at most its allotted markers. At the
maximum, the possible excesses are either zero alone or the full
nonnegative ray. Only existence of some representative is needed. -/
namespace Observations.Examples

def RangeAt (wide : Bool) (a : Int) := 0 ≤ a ∧ (wide = false → a = 0)

def Crest (m h : Nat) (wide : Bool) (q : Query Bool) :=
  (∀ x, Yes first m q x → x.level ≤ h ∧ (x.level = h → RangeAt wide (balance x.side))) ∧
  ∀ a, RangeAt wide a → ∃ x, x.level = h ∧ balance x.side = a ∧ Yes first m q x

variable {m h i j : Nat} {u v : Bool} {q r : Query Bool} {a b : Int}

theorem plain_crest (l : 0 < i) (g : i < m) : Crest m i false (block i) := by
  constructor
  · intro x p
    have s := (short_spelling ((block_read first l g x).mp p) g).2
    unfold size at s
    refine ⟨by omega,fun e => ?_⟩
    rw [List.eq_nil_of_length_eq_zero (by omega : x.side.length = 0)]
    exact ⟨by decide,fun _ => rfl⟩
  · intro a e
    refine ⟨markers i l,rfl,(e.2 rfl).symm,?_⟩
    exact (block_read first l g _).mpr ⟨_,same_refl _,Nat.add_zero i⟩

theorem missing_crest (hm : 2 ≤ m) : Crest m (m-1) true (missingB m) := by
  constructor
  · intro x p
    obtain ⟨l,g⟩ := (missing_correct hm).mp p
    refine ⟨by omega,fun _ => ⟨?_,by simp⟩⟩
    rw [balance,List.count_eq_zero.mpr g]
    omega
  · intro a e
    have t := e.1
    refine ⟨atLevel (m-1) (by omega) (List.replicate a.toNat A),rfl,?_,(missing_correct hm).mpr ?_⟩
    · simp [atLevel,balance,List.count_replicate,A,B]
      omega
    · exact ⟨by dsimp [atLevel]; omega, by simp [atLevel,A,B]⟩

theorem range_join (p : RangeAt u a) (g : RangeAt v b) : RangeAt (u || v) (a+b) := by
  obtain ⟨x,y⟩ := p
  obtain ⟨z,t⟩ := g
  refine ⟨by omega,fun e => ?_⟩
  obtain ⟨l,f⟩ := Bool.or_eq_false_iff.mp e
  rw [y l,t f]; rfl

theorem range_cut (p : RangeAt (u || v) a) :
    ∃ b c, b+c=a ∧ RangeAt u b ∧ RangeAt v c := by
  cases u
  · exact ⟨0,a,Int.zero_add _,⟨by decide,fun _ => rfl⟩,by simpa using p⟩
  exact ⟨a,0,Int.add_zero _,⟨p.1,by simp⟩,⟨by decide,fun _ => rfl⟩⟩

theorem crest_join (p : Crest m i u q) (g : Crest m j v r) :
    Crest m (i+j) (u || v) (.parts q r) := by
  constructor
  · rintro x ⟨s,t,e,f,y⟩
    obtain ⟨l,z⟩ := p.1 s f
    obtain ⟨w,d⟩ := g.1 t y
    have eq : s.level + t.level = x.level := e.1
    refine ⟨by omega,fun h => ?_⟩
    rw [← preserved (same_state e)]
    simp only [plus,balance_add]
    exact range_join (z (by omega)) (d (by omega))
  · intro a e
    obtain ⟨b,c,l,d,f⟩ := range_cut e
    obtain ⟨x,h,t,s⟩ := p.2 _ d
    obtain ⟨y,w,z,k⟩ := g.2 _ f
    exact ⟨plus x y,by simp only [plus,h,w],by simp only [plus,balance_add,t,z,l],
      x,y,same_refl _,s,k⟩

theorem crest_read (p : Crest m h true q) (l : m ≤ h) (x : Obj Bool) (hx : x.level = h) :
    Yes first m q x ↔ 0 ≤ balance x.side := by
  constructor
  · exact fun g => ((p.1 x g).2 hx).1
  · intro a
    obtain ⟨y,f,b,g⟩ := p.2 _ ⟨a,by simp⟩
    have e : Same first m y x :=
      (high_iff (by omega : m ≤ y.level)).mpr ⟨f.trans hx.symm,balance_iff.mpr b⟩
    exact (respects _ e).mp g

end Observations.Examples
