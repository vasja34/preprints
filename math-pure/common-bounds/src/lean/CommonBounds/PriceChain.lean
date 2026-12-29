module

public import CommonBounds.OneCap
public import CommonBounds.Tail

/-! # Prescribing several diagonal entries of a covering copula
The first coordinate of a mark is a cut, the second is the requested value.
No regularity or symmetry of a competing cover is assumed. -/
@[expose] public section
noncomputable section
namespace CommonBounds.Price

abbrev Mark := ℝ × ℝ

def Fits (P : Sheet → Prop) (m : Mark) : Prop :=
  UnitPt m.1 ∧ m.2 ≤ m.1 ∧ ∀ ⦃F⦄, P F → F m.1 m.1 ≤ m.2

/-- Each of the two suprema equals the smaller margin. They need not be attained. -/
def Crossed (P : Sheet → Prop) (m n : Mark) : Prop :=
  m.1 ≤ n.1 ∧
  (∀ r, (∀ ⦃F⦄, P F → F m.1 n.1 ≤ r) → m.1 ≤ r) ∧
  (∀ r, (∀ ⦃F⦄, P F → F n.1 m.1 ≤ r) → m.1 ≤ r)

def Apart (m n : Mark) : Prop := 2*m.1-m.2 ≤ n.2

def realizes (P : Sheet → Prop) (ms : List Mark) : Prop :=
  ∃ B, Copula B ∧ Covers P B ∧ ∀ m ∈ ms, B m.1 m.1 = m.2

def assemble : List Mark → Sheet
  | [] => fun x y => min x y
  | m :: ms => fun x y => min (cap m.1 m.2 x y) (assemble ms x y)

variable {P : Sheet → Prop} {m n : Mark} {ms : List Mark} {c : ℝ} {B : Sheet}

theorem room (f : Family P) (h : Fits P m) : 0 ≤ m.2 ∧ 2*m.1-m.2 ≤ 1 := by
  obtain ⟨F,p⟩ := f.exists_input
  have b := f.laws p
  exact ⟨(b.nonneg h.1 h.1).trans (h.2.2 p),by linarith only [b.lower h.1 h.1,h.2.2 p]⟩

theorem cross_cost (k : Crossed P m n) (u : UnitPt m.1) (v : UnitPt n.1)
    (b : Copula B) (r : Covers P B) : 2*m.1 ≤ B m.1 m.1+B n.1 n.1 := by
  have e := k.2.1 (B m.1 n.1) fun _ p => r p u v
  have g := k.2.2 (B n.1 m.1) fun _ p => r p v u
  have a := b.rect u.1 k.1 v.2 u.1 k.1 v.2
  unfold Mass at a
  linarith only [e,g,a]

theorem must_pay (k : ms.IsChain (Crossed P)) (b : Copula B) (r : Covers P B)
    (u : ∀ z ∈ ms, UnitPt z.1) (e : ∀ z ∈ ms, B z.1 z.1 = z.2) :
    ms.IsChain Apart := by
  induction ms with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have h := List.isChain_cons_cons.mp k
      refine List.isChain_cons_cons.mpr ⟨?_,ih h.2
        (fun z g => u z (List.mem_cons_of_mem _ g))
        (fun z g => e z (List.mem_cons_of_mem _ g))⟩
      have a := cross_cost h.1 (u x (by simp)) (u y (by simp)) b r
      rw [e x (by simp),e y (by simp)] at a
      unfold Apart
      linarith

theorem assembly (f : Family P) (good : ∀ z ∈ ms, Fits P z) (apart : ms.IsChain Apart)
    (lower : ∀ m' l, ms = m'::l → c ≤ m'.2) :
    Copula (assemble ms) ∧ Covers P (assemble ms) ∧
    (∀ z ∈ ms, c ≤ z.1 ∧ assemble ms z.1 z.1 = z.2) ∧
    ∀ ⦃x y⦄, UnitPt x → UnitPt y → x ≤ c → assemble ms x y = min x y := by
  induction ms generalizing c with
  | nil =>
    refine ⟨⟨fun _ a => min_eq_left a.1,fun _ a => min_eq_right a.1,
      fun _ a => min_eq_right a.2,fun _ a => min_eq_left a.2,
      fun _ _ _ _ _ i _ _ j _ => min_mass i j⟩,?_,by simp,fun _ _ _ _ _ => rfl⟩
    intro F h _ _ i j
    exact le_min ((f.laws h).le_x i j) ((f.laws h).le_y i j)
  | cons z zs ih =>
    have p := good z (by simp)
    have base := lower z zs rfl
    have range := room f p
    let endpt := 2*z.1-z.2
    have before : z.1 ≤ endpt := by unfold endpt; linarith only [p.2.1]
    have next : ∀ m' l, zs = m'::l → endpt ≤ m'.2 := by
      rintro w l rfl
      exact (List.isChain_cons_cons.mp apart).1
    obtain ⟨b,r,t,u⟩ := ih (fun w e => good w (List.mem_cons_of_mem _ e)) apart.tail next
    have mid : UnitPt endpt := ⟨p.1.1.trans before,range.2⟩
    have head := cap_law range.1 range.2
    refine ⟨cut_min head b mid (fun _ _ _ _ h => cap_high h) u,?_,?_,?_⟩
    · intro F e _ _ i j
      exact le_min (cap_above (f.laws e) p.1 (p.2.2 e) i j) (r e i j)
    · intro w hw
      have m₀ := base.trans p.2.1
      rcases List.mem_cons.mp hw with h|h
      · subst w
        refine ⟨m₀,?_⟩
        simp only [assemble,cap_at p.2.1,u p.1 p.1 before,min_self,min_eq_left p.2.1]
      obtain ⟨i,j⟩ := t w h
      have g := (good w (List.mem_cons_of_mem z h)).2.1
      refine ⟨m₀.trans (before.trans i),?_⟩
      simp only [assemble,cap_high i,j,min_self,min_eq_right g]
    intro x y i j l
    simp only [assemble,cap_low (l.trans base),u i j (l.trans ((base.trans p.2.1).trans before)),min_self]

theorem chain_iff (f : Family P) (u : ∀ z ∈ ms, UnitPt z.1) (k : ms.IsChain (Crossed P)) :
    realizes P ms ↔ (∀ z ∈ ms, Fits P z) ∧ ms.IsChain Apart := by
  constructor
  · rintro ⟨B,b,r,e⟩
    refine ⟨?_,must_pay k b r u e⟩
    intro z i
    have a := u z i
    exact ⟨a,(e z i).ge.trans (b.le_x a a),fun _ p => (r p a a).trans (e z i).le⟩
  rintro ⟨d,h⟩
  have start : ∀ m' l, ms = m'::l → (0:ℝ) ≤ m'.2 := by
    rintro w l rfl
    exact (room f (d w (by simp))).1
  obtain ⟨b,r,e,_⟩ := assembly f d h start
  exact ⟨assemble ms,b,r,fun z i => (e z i).2⟩

end CommonBounds.Price
