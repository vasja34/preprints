module

public import CopulaIntervals.Rounding

@[expose] public section

namespace Crossing

/-- A true entry forbids the corresponding box. -/
structure Missing where
  nw : Bool
  ne : Bool
  sw : Bool
  se : Bool

def Joint {R : Type} [Zero R] [Add R] [LE R]
    (m : Missing) (k x y a b c d : R) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
  a+b+c+d = k ∧ c+d = x ∧ b+d = y ∧
  (m.nw → a = 0) ∧ (m.ne → b = 0) ∧ (m.sw → c = 0) ∧ (m.se → d = 0)

theorem possibilities (m : Missing) (k x y t : ℝ) :
    (∃ a b c, Joint m k x y a b c t) ↔
    max 0 (x+y-k) ≤ t ∧ t ≤ min x y ∧
    (m.nw → t = x+y-k) ∧ (m.ne → t = y) ∧
    (m.sw → t = x) ∧ (m.se → t = 0) := by
  rw [max_le_iff,le_min_iff]
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,ht,s,r,q,e,f,g,h⟩
    exact ⟨⟨ht,by linarith⟩,⟨by linarith,by linarith⟩,fun u => by linarith [e u],
      fun u => by linarith [f u],fun u => by linarith [g u],h⟩
  · rintro ⟨⟨ht,ha⟩,⟨hc,hb⟩,e,f,g,h⟩
    exact ⟨k-x-y+t,y-t,x-t,by linarith,by linarith,by linarith,ht,by linarith,
      by linarith,by linarith,fun u => by linarith [e u],fun u => by linarith [f u],
      fun u => by linarith [g u],h⟩

/-- Every forbidden support is respected, also when several entries must vanish. -/
theorem integer_lift (m : Missing) (k x y : ℤ) :
    (∃ a b c d : ℝ, Joint m (k:ℝ) x y a b c d) ↔
    ∃ a b c d : ℤ, Joint m k x y a b c d := by
  constructor
  · rintro ⟨a,b,c,t,H⟩
    have z := (possibilities m k x y t).mp ⟨a,b,c,H⟩
    rw [max_le_iff,le_min_iff] at z
    obtain ⟨⟨ht,ha⟩,⟨hc,hb⟩,e,f,g,h⟩ := z
    have low : x+y-k ≤ ⌊t⌋ := Int.le_floor.mpr (by push_cast; exact ha)
    have up (u : ℤ) (p : t ≤ u) : ⌊t⌋ ≤ u := by simpa using Int.floor_mono p
    have pos : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht
    have ux := up x hc
    have uy := up y hb
    refine ⟨k-x-y+⌊t⌋,y-⌊t⌋,x-⌊t⌋,⌊t⌋,by omega,by omega,by omega,pos,
            by omega,by omega,by omega,?_,?_,?_,?_⟩
    · intro u
      have eq : t = ((x+y-k:ℤ):ℝ) := by push_cast; exact e u
      rw [eq,Int.floor_intCast]
      omega
    · intro u
      rw [f u,Int.floor_intCast,sub_self]
    · intro u
      rw [g u,Int.floor_intCast,sub_self]
    · intro u
      rw [h u,Int.floor_zero]
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,s,r,q,e,f,g,h⟩
    refine ⟨a,b,c,d,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact_mod_cast ha
    · exact_mod_cast hb
    · exact_mod_cast hc
    · exact_mod_cast hd
    · exact_mod_cast s
    · exact_mod_cast r
    · exact_mod_cast q
    · exact fun u => by rw [e u,Int.cast_zero]
    · exact fun u => by rw [f u,Int.cast_zero]
    · exact fun u => by rw [g u,Int.cast_zero]
    · exact fun u => by rw [h u,Int.cast_zero]

end Crossing
