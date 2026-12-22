module

public import CubicLifts.LocalProfile

/-! A control observation. For the x-coordinate the complete profile and
one exact harmonic have precisely the same fibres of coefficient lifts. -/

@[expose] public section
namespace CubicLifts
open Finset
variable {p k : ℕ} [Fact p.Prime] {a : ZMod p × ZMod p}

theorem profile_from_marks {d : Level p k × Level p k} {c c' : Lifts k a}
    (h : ∀ P, contact a (pairMap (reduce p k) d) P →
      ∃ U : Mark k a, U.d = d ∧ U.P = P ∧ U.height c = U.height c') :
    profile c.val d = profile c'.val d := by
  funext t
  rw [split_profile (reduce p k),split_profile (reduce p k)]
  apply sum_congr rfl
  intro P _
  by_cases hf : cubic a P = 0
  · by_cases hj : jet a (pairMap (reduce p k) d) P = 0
    · obtain ⟨U,rfl,rfl,hU⟩ := h P ⟨hf,hj⟩
      exact U.same_part hU t
    rw [part_simple (level_map p k) (by rw [c.property];exact hj),
      part_simple (level_map p k) (by rw [c'.property];exact hj),c.property,c'.property]
  · have e (w : Lifts k a) : part (reduce p k) w.val d t P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hx
      exact hf (by rw [← w.property]; exact (part_reduces hx).1)
    rw [e c,e c']

def rootsOf (a : ZMod p × ZMod p) := univ.filter fun x => x^3+a.1*x+a.2 = 0

theorem horizontal_contact (hp : 5 ≤ p) (a : ZMod p × ZMod p) (P : ZMod p × ZMod p) :
    contact a (1,0) P ↔ P.1 ∈ rootsOf a ∧ P.2 = 0 := by
  simp only [contact,cubic,jet,zero_mul,mul_one,zero_add,rootsOf,mem_filter,mem_univ,
    true_and,mul_eq_zero,two_ne hp,false_or]
  constructor <;> rintro ⟨h,e⟩ <;> refine ⟨?_,e⟩ <;> simpa [e] using h

theorem horizontal_marks (hp : 5 ≤ p) (a : ZMod p × ZMod p) :
    abscissae a (1,0) = rootsOf a := by
  ext x
  rw [abscissae,mem_image]
  constructor
  · rintro ⟨P,hP,rfl⟩
    exact ((horizontal_contact hp a P).mp (mem_filter.mp hP).2).1
  · intro h
    exact ⟨(x,0),mem_filter.mpr ⟨mem_univ _,(horizontal_contact hp a _).mpr ⟨h,rfl⟩⟩,rfl⟩

def rootMark (hp : 5 ≤ p) (hs : smooth a) (k : ℕ) {x : ZMod p} (hx : x ∈ rootsOf a) :
    Mark k a where
  d := (1,0)
  P := (x,0)
  hp := hp
  hs := hs
  hd := Or.inl isUnit_one
  ho := by
    rw [show pairMap (reduce p k) (1,0) = (1,0) by simp [pairMap]]
    exact ⟨(horizontal_contact hp a _).mpr ⟨hx,rfl⟩, by simp [bend]⟩

theorem horizontal_equivalence (hp : 5 ≤ p) (hs : smooth a) (c c' : Lifts k a) :
    harmonic c.val (1,0) = harmonic c'.val (1,0) ↔
      profile c.val (1,0) = profile c'.val (1,0) := by
  constructor
  · intro e
    apply profile_from_marks
    rintro ⟨x,y⟩ h
    rw [show pairMap (reduce p k) (1,0) = (1,0) by simp [pairMap],horizontal_contact hp] at h
    let U := rootMark hp hs k h.1
    exact ⟨U,rfl,Prod.ext rfl h.2.symm,U.determined e⟩
  · intro e; rw [harmonic_profile,harmonic_profile,e]

abbrev Survivors (c : Lifts k a) :=
  {w : Lifts k a // profile w.val (1,0) = profile c.val (1,0)}

theorem single_root (hp : 5 ≤ p) (hs : smooth a) (c : Lifts k a)
    {x : ZMod p} (hx : rootsOf a = {x}) :
    Fintype.card (Survivors c) = p^(k+1) := by
  let U := rootMark hp hs k (show x ∈ rootsOf a by simp [hx])
  let f : Survivors c → Above k a.1 := fun w =>
    ⟨w.val.val.1,congrArg Prod.fst w.val.property⟩
  have inj : Function.Injective f := by
    intro w v he
    have h := U.determined ((horizontal_equivalence hp hs w.val v.val).mpr
      (w.property.trans v.property.symm))
    obtain ⟨r,_,hr⟩ := U.linear_constraint h
    have e : w.val.val.1 = v.val.val.1 := congrArg Subtype.val he
    rw [e,sub_self,mul_zero,zero_add] at hr
    exact Subtype.ext (Subtype.ext (Prod.ext e (sub_eq_zero.mp hr).symm))
  have sur : Function.Surjective f := by
    intro t
    let X := U.point c
    let b := c.val.2 - (t.val-c.val.1)*X.1
    have ht : reduce p k t.val = reduce p k c.val.1 :=
      t.property.trans (congrArg Prod.fst c.property).symm
    let v : Lifts k a := ⟨(t.val,b),Prod.ext t.property (by
      change reduce p k b = a.2
      simp only [b,map_sub,map_mul,ht,sub_self,zero_mul,sub_zero]
      exact congrArg Prod.snd c.property)⟩
    have hp' : contact v.val U.d X := by
      have hh : contact c.val U.d X := (U.point_spec c).2
      refine ⟨?_,by simpa [jet,U,rootMark] using hh.2⟩
      have h := hh.1
      simp only [v,b,cubic] at h ⊢
      linear_combination h
    have he : U.point v = X := (U.exists_unique v).unique (U.point_spec v) ⟨(U.point_spec c).1,hp'⟩
    have eq : U.height v = U.height c := Subtype.ext (congrArg (phase U.d) he)
    have H : profile v.val (1,0) = profile c.val (1,0) := by
      apply profile_from_marks
      intro P h
      rw [show pairMap (reduce p k) (1,0) = (1,0) by simp [pairMap],
        horizontal_contact hp,hx,mem_singleton] at h
      exact ⟨U,rfl,Prod.ext h.1.symm h.2.symm,eq⟩
    exact ⟨⟨v,H⟩,rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)).trans (above_card k a.1)

theorem horizontal_count (hp : 5 ≤ p) (hs : smooth a) (c : Lifts k a) :
    Fintype.card (Survivors c) = p^((2-min 2 (rootsOf a).card)*(k+1)) := by
  unfold Survivors
  rw [Fintype.card_subtype]
  rcases lt_or_ge (rootsOf a).card 2 with h | h
  · by_cases hz : (rootsOf a).card = 0
    · have he (v : Lifts k a) : profile v.val (1,0) = profile c.val (1,0) := by
        apply profile_from_marks
        intro P ht
        rw [show pairMap (reduce p k) (1,0) = (1,0) by simp [pairMap],
          horizontal_contact hp,card_eq_zero.mp hz] at ht
        exact (notMem_empty _ ht.1).elim
      simp [he,hz,lifts_card]
    · have h₁ : (rootsOf a).card = 1 := by omega
      obtain ⟨x,hx⟩ := card_eq_one.mp h₁
      have hh := single_root hp hs c hx
      unfold Survivors at hh
      rw [Fintype.card_subtype] at hh
      simpa [h₁] using hh
  · have hi : Function.Injective (fun z : Lifts k a => harmonic z.val (1,0)) := by
      apply (exact_criterion hp hs (Or.inl isUnit_one)).mpr
      simpa only [pairMap,map_one,map_zero,horizontal_marks hp] using h
    rw [min_eq_left h,tsub_self,zero_mul,pow_zero,card_eq_one]
    exact ⟨c,by ext v; simp only [mem_filter,mem_univ,true_and,mem_singleton,
      ← horizontal_equivalence hp hs]; exact hi.eq_iff⟩

end CubicLifts
