import Splitting.Fibres

namespace Splitting.Gluing
open Splitting Splitting.Term Splitting.Marks Splitting.Panels

variable {I : Type} {D K : I → Term} {x y z g : Term}

/-- Finite joining and reversal, with structural replacement at any stage. -/
inductive Woven (D : I → Term) : Term → Prop where
  | start : Woven D c
  | take (i : I) : Woven D (D i)
  | replace {x y : Term} : Woven D x → x ≃ₛ y → Woven D y
  | pair {x y : Term} : Woven D x → Woven D y → Woven D (x ◇ y)
  | flip {x : Term} : Woven D x → Woven D (mirror x)

def strokes : Nat → Term
  | 0 => c
  | n + 1 => strokes n ◇ a

theorem strokes_join (n m : Nat) : strokes (n+m) ≃ₛ strokes n ◇ strokes m := by
  induction m with
  | zero => exact (neutral _).symm
  | succ m ih =>
    rw [Nat.add_succ, strokes, strokes]
    exact (Eqv.pair ih (.refl _)).trans (.assoc _ _ _)

theorem strokes_run (r : Run) : ∃ n, runOf a r ≃ₛ strokes n := by
  induction r with
  | tip => exact ⟨1, (first_neutral _).symm⟩
  | more r ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+1, .pair h (.refl _)⟩

theorem strokes_cover (x : Term) : ∃ n, x ≃ₛ strokes n ∨ mirror x ≃ₛ strokes n := by
  have h := reduces x
  cases e : normal x with
  | mid =>
    rw [e] at h
    exact ⟨0,.inl h⟩
  | pos r =>
    rw [e] at h
    obtain ⟨n,hp⟩ := strokes_run r
    exact ⟨n,.inl (h.trans hp)⟩
  | neg r =>
    rw [e] at h
    obtain ⟨n,hp⟩ := strokes_run r
    have hr := mirror_congr h
    rw [showForm, mirror_run] at hr
    exact ⟨n,.inr (hr.trans hp)⟩

theorem least_strokes {p : Nat → Prop} (h : ∃ n, p n) :
    ∃ m, p m ∧ ∀ n, p n → m ≤ n := by
  classical
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : ∃ t, t < n ∧ p t
    · obtain ⟨t,lt,ht⟩ := b
      exact ih t lt ht
    · exact ⟨n,hn,fun t ht => Nat.le_of_not_gt (fun lt => b ⟨t,lt,ht⟩)⟩

theorem woven_strokes (someRow : ∃ i, ¬ D i ≃ₛ c) :
    ∃ n, Woven D (strokes n) ∧ ¬ strokes n ≃ₛ c := by
  obtain ⟨i,ne⟩ := someRow
  obtain ⟨n,h|h⟩ := strokes_cover (D i)
  · exact ⟨n,.replace (.take i) h,fun k => ne (h.trans k)⟩
  · refine ⟨n,.replace (.flip (.take i)) h,fun k => ne ?_⟩
    have r := mirror_congr (h.trans k)
    rw [reverse_twice] at r
    exact r

theorem packets {m : Nat}
    (stock : Woven D (strokes m)) (hm : ¬ strokes m ≃ₛ c)
    (least : ∀ n, Woven D (strokes n) ∧ ¬ strokes n ≃ₛ c → m ≤ n)
    (n : Nat) (made : Woven D (strokes n)) :
    ∃ z, act (strokes m) z ≃ₛ strokes n := by
  have positive : 0 < m := Nat.pos_of_ne_zero (fun k => by rw [k] at hm; exact hm (.refl _))
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : strokes n ≃ₛ c
    · exact ⟨c,(act_neutral _).trans h.symm⟩
    have mn := least n ⟨made,h⟩
    have whole : strokes n ≃ₛ strokes (n-m) ◇ strokes m := by
      have j := strokes_join (n-m) m
      rw [Nat.sub_add_cancel mn] at j
      exact j
    have remainder : Woven D (strokes (n-m)) :=
      .replace (.pair (.replace made whole) (.flip stock)) (undo_common _ _)
    obtain ⟨z,hz⟩ := ih (n-m) (Nat.sub_lt (Nat.lt_of_lt_of_le positive mn) positive) remainder
    refine ⟨z ◇ a, (join_data _ _ _).trans ((Eqv.pair hz ?_).trans whole.symm)⟩
    rw [act_mark]
    exact .refl _

theorem woven_generator (someRow : ∃ i, ¬ D i ≃ₛ c) :
    ∃ g, Woven D g ∧ ¬ g ≃ₛ c ∧ ∀ i, ∃ z, act g z ≃ₛ D i := by
  obtain ⟨m,⟨stock,hg⟩,least⟩ := least_strokes (woven_strokes someRow)
  refine ⟨strokes m,stock,hg,fun i => ?_⟩
  obtain ⟨n,h|h⟩ := strokes_cover (D i)
  · obtain ⟨z,hz⟩ := packets stock hg least n (.replace (.take i) h)
    exact ⟨z,hz.trans h.symm⟩
  · obtain ⟨z,hz⟩ := packets stock hg least n (.replace (.flip (.take i)) h)
    have k := mirror_congr (hz.trans h.symm)
    rw [reverse_twice] at k
    exact ⟨mirror z,(must_reverse (lawful _) z).trans k⟩

theorem woven_lift (names : ∀ i, act g (K i) ≃ₛ D i) (made : Woven D x) :
    ∃ y, Woven K y ∧ act g y ≃ₛ x := by
  induction made with
  | start => exact ⟨c,.start,act_neutral _⟩
  | take i => exact ⟨K i,.take i,names i⟩
  | replace _ e ih =>
    obtain ⟨y,h,k⟩ := ih
    exact ⟨y,h,k.trans e⟩
  | pair _ _ ih jh =>
    obtain ⟨y,h,k⟩ := ih
    obtain ⟨z,p,t⟩ := jh
    exact ⟨y ◇ z,.pair h p,(join_data _ _ _).trans (.pair k t)⟩
  | flip _ ih =>
    obtain ⟨y,h,k⟩ := ih
    exact ⟨mirror y,.flip h,(must_reverse (lawful _) _).trans (mirror_congr k)⟩

theorem primitive_codes (someRow : ∃ i, ¬ D i ≃ₛ c) :
    ∃ g, ¬ g ≃ₛ c ∧ ∃ K : I → Term, (∀ i, act g (K i) ≃ₛ D i) ∧ Woven K a := by
  obtain ⟨u,hu,ne,hit⟩ := woven_generator someRow
  let L := fun i => Classical.choose (hit i)
  have names : ∀ i, act u (L i) ≃ₛ D i := fun i => Classical.choose_spec (hit i)
  obtain ⟨t,ht,eq⟩ := woven_lift names hu
  refine ⟨u,ne,L,names,.replace ht ((faithful u ne t a).mp ?_)⟩
  rw [act_mark]
  exact eq

theorem doubles_closed (given : ∀ i, ∃ y, K i ≃ₛ y ◇ y) (made : Woven K x) :
    ∃ t, x ≃ₛ t ◇ t := by
  induction made with
  | start => exact ⟨c, cc.symm⟩
  | take i => exact given i
  | replace _ e ih =>
    obtain ⟨y,h⟩ := ih
    exact ⟨y,e.symm.trans h⟩
  | pair _ _ ih jh =>
    obtain ⟨y,h⟩ := ih
    obtain ⟨z,k⟩ := jh
    exact ⟨y ◇ z,(Eqv.pair h k).trans (shuffle _ _ _ _)⟩
  | flip _ ih =>
    obtain ⟨y,h⟩ := ih
    exact ⟨mirror y,mirror_congr h⟩

theorem doubles_cases (x : Term) :
    (∃ t, x ≃ₛ t ◇ t) ∨ (∃ t, x ≃ₛ t ◇ t ◇ a) := by
  induction x with
  | a => exact .inr ⟨c, ((Eqv.pair cc (.refl a)).trans (first_neutral _)).symm⟩
  | b => exact .inr ⟨b, (place b a).symm⟩
  | c => exact .inl ⟨c,cc.symm⟩
  | join x y ix iy =>
    rcases ix with ⟨t,h⟩|⟨t,h⟩ <;> rcases iy with ⟨u,k⟩|⟨u,k⟩
    · exact .inl ⟨t ◇ u,(Eqv.pair h k).trans (shuffle _ _ _ _)⟩
    · exact .inr ⟨t ◇ u,(Eqv.pair h k).trans
        ((Eqv.assoc _ _ _).symm.trans (.pair (shuffle _ _ _ _) (.refl _)))⟩
    · exact .inr ⟨u ◇ t,(Eqv.swap _ _).trans ((Eqv.pair k h).trans
        ((Eqv.assoc _ _ _).symm.trans (.pair (shuffle _ _ _ _) (.refl _))))⟩
    · exact .inl ⟨t ◇ u ◇ a,(Eqv.pair h k).trans
        ((shuffle _ _ _ _).trans ((Eqv.pair (shuffle _ _ _ _) (.refl _)).trans (shuffle _ _ _ _)))⟩

theorem odd_name (span : Woven K a) : ∃ i t, K i ≃ₛ t ◇ t ◇ a := by
  apply Classical.byContradiction
  intro bad
  have all : ∀ i, ∃ t, K i ≃ₛ t ◇ t := by
    intro i
    rcases doubles_cases (K i) with even|⟨t,h⟩
    · exact even
    · exact False.elim (bad ⟨i,t,h⟩)
  obtain ⟨t,k⟩ := doubles_closed all span
  have eq : act (a ◇ a) t ≃ₛ a := k.symm
  rcases (build_mark _ _).mp eq with ⟨h,_⟩|⟨h,_⟩
  · exact distinct_letters.2.1 h.symm
  · have e := (normal_iff _ _).mp h
    cases e

end Splitting.Gluing
