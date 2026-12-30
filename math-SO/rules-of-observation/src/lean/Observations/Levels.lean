import Observations.Ideals

/-! The restricted action includes BOTH coordinate projections. Only
one of the transfers is restricted. The case m = 0 is included. -/
namespace Observations.Ideals

def rect (a b : Nat) (x y : Int) := (a:Int) ∣ x ∧ (b:Int) ∣ y

structure AtLevel (m q : Nat) (H : Int → Int → Prop) : Prop where
  large : ∀ x y, rect q q x y → H x y
  zero : H 0 0
  sub : ∀ x y u v, H x y → H u v → H (x-u) (y-v)
  act : ∀ x y (r s t w : Int), H x y → H (x*r+y*s) (x*(m*t)+y*w)

variable {H : Int → Int → Prop} {m q a b : Nat}

theorem coordinates (h : AtLevel m q H) :
    ∃ a b, H = rect a b ∧ b ∣ q ∧ a ∣ b ∧ b ∣ m*a := by
  obtain ⟨a,A⟩ := principal (H:=fun x => H x 0) h.zero
    (fun x y u v => by simpa using h.sub _ _ _ _ u v)
    (fun x t u => by simpa using h.act _ _ t 0 0 0 u)
  obtain ⟨b,B⟩ := principal (H:=H 0) h.zero
    (fun x y u v => by simpa using h.sub _ _ _ _ u v)
    (fun x t u => by simpa using h.act _ _ 0 0 0 t u)
  refine ⟨a,b,funext fun x => funext fun y => propext ?_,?_,?_,?_⟩
  · constructor
    · intro u
      exact ⟨(A _).mp (by simpa using h.act _ _ 1 0 0 0 u),
             (B _).mp (by simpa using h.act _ _ 0 0 0 1 u)⟩
    rintro ⟨u,v⟩
    simpa using h.sub _ _ _ _ ((A _).mpr u) (h.sub _ _ _ _ h.zero ((B _).mpr v))
  · exact Int.natCast_dvd_natCast.mp ((B _).mp (h.large 0 q ⟨Int.dvd_zero _,Int.dvd_refl _⟩))
  · have z := h.act 0 b 0 1 0 0 ((B _).mpr (Int.dvd_refl _))
    exact Int.natCast_dvd_natCast.mp ((A _).mp (by simpa using z))
  have z := h.act a 0 0 0 1 0 ((A _).mpr (Int.dvd_refl _))
  apply Int.natCast_dvd_natCast.mp
  exact (B _).mp (by simpa [Int.mul_comm] using z)

theorem suffice (l : b ∣ q) (u : a ∣ b) (v : b ∣ m*a) : AtLevel m q (rect a b) where
  large _ _ h := ⟨Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_trans u l)) h.1,
                  Int.dvd_trans (Int.natCast_dvd_natCast.mpr l) h.2⟩
  zero := ⟨Int.dvd_zero _,Int.dvd_zero _⟩
  sub _ _ _ _ h g := ⟨Int.dvd_sub h.1 g.1,Int.dvd_sub h.2 g.2⟩
  act x y r s t w h := by
    refine ⟨Int.dvd_add (Int.dvd_mul_of_dvd_left h.1)
      (Int.dvd_mul_of_dvd_left (Int.dvd_trans (Int.natCast_dvd_natCast.mpr u) h.2)),
      Int.dvd_add ?_ (Int.dvd_mul_of_dvd_left h.2)⟩
    obtain ⟨f,e⟩ := h.1
    rw [show x*(m*t) = ↑(m*a)*(f*t) by rw [e,Int.natCast_mul]; grind]
    exact Int.dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr v)

theorem levels (p : 0 < q) :
    AtLevel m q H ↔ ∃ a d, 0 < a ∧ 0 < d ∧ a*d ∣ q ∧ d ∣ m ∧ H = rect a (a*d) := by
  constructor
  · intro h
    obtain ⟨a,b,e,l,⟨d,rfl⟩,v⟩ := coordinates h
    have ha : 0 < a := Nat.pos_of_dvd_of_pos (Nat.dvd_trans (Nat.dvd_mul_right a d) l) p
    have hd : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_trans (Nat.dvd_mul_left d a) l) p
    rw [Nat.mul_comm m] at v
    exact ⟨a,d,ha,hd,l,Nat.dvd_of_mul_dvd_mul_left ha v,e⟩
  rintro ⟨a,d,_,_,l,⟨f,e⟩,rfl⟩
  exact suffice l (Nat.dvd_mul_right a d) ⟨f,by rw [e]; grind⟩

theorem strict_gap {p : Nat} (hp : Prime p) :
    (∃ H, AtLevel m p H ∧ H ≠ rect 1 1 ∧ H ≠ rect p p) ↔ p ∣ m := by
  have np : ¬ p ∣ 1 := fun h => by have := Nat.le_of_dvd (by decide) h; have := hp.1; omega
  constructor
  · rintro ⟨H,h,u,v⟩
    obtain ⟨a,b,rfl,l,z,k⟩ := coordinates h
    rcases hp.2 b l with rfl | rfl
    · have := Nat.eq_one_of_dvd_one z
      exact False.elim (u (by rw [this]))
    rcases hp.2 a z with rfl | rfl
    · simpa using k
    exact False.elim (v rfl)
  intro d
  refine ⟨rect 1 p, suffice (Nat.dvd_refl _) (Nat.one_dvd _) (by simpa using d),?_,?_⟩
  · intro e
    have h : rect 1 p 0 1 := by rw [e]; simp [rect]
    exact np (Int.natCast_dvd_natCast.mp h.2)
  intro e
  have h : rect p p 1 0 := by rw [← e]; simp [rect]
  exact np (Int.natCast_dvd_natCast.mp h.1)

end Observations.Ideals
