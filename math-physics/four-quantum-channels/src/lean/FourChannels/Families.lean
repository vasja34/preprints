module

public import FourChannels.Transport

@[expose] public section
noncomputable section

/-! The independent-copy version and the multiplicative family version coincide.
Only positive arities are constrained. -/

namespace FourChannels
open Finset
variable {D : Type} {m n : ℕ}

abbrev Chain (D : Type) := (k : ℕ) → Table (Word D k)
abbrev Mat (D : Type) := Matrix D D ℂ

def join (x : Quad (Word D m)) (y : Quad (Word D n)) : Quad (Word D (m+n)) :=
  (x.zip y).map (Fin.appendEquiv m n)

def splitEntries (U : Table (Word D m)) (V : Table (Word D n))
    (S : Table (Word D (m+n))) : Prop := ∀ x y, S (join x y) = U x * V y

def times (X : Mat (Word D m)) (Y : Mat (Word D n)) : Mat (Word D (m+n)) :=
  let e := (Fin.appendEquiv (α := D) m n).symm
  Matrix.of fun i j => X (e i).1 (e j).1 * Y (e i).2 (e j).2

theorem times_apply (X : Mat (Word D m)) (Y : Mat (Word D n))
    (u v : Word D m × Word D n) :
    times X Y (Fin.appendEquiv m n u) (Fin.appendEquiv m n v) = X u.1 v.1 * Y u.2 v.2 := by
  simp [times]

theorem join_surjective (z : Quad (Word D (m+n))) :
    ∃ x y, join (m := m) (n := n) x y = z := by
  let v := z.map (Fin.appendEquiv m n).symm
  refine ⟨v.map Prod.fst,v.map Prod.snd,?_⟩
  change v.map (Fin.appendEquiv m n) = z
  simp only [v,Quad.map_map,Equiv.apply_symm_apply,Quad.map_id]

theorem split_power (T : Table D) (m n : ℕ) :
    splitEntries (power T m) (power T n) (power T (m+n)) := by
  intro x y
  rw [power,Fin.prod_univ_add,power,power]
  simp [join,Quad.zip,Quad.map,Fin.appendEquiv]

variable [Fintype D] [DecidableEq D]

omit [Fintype D] in
theorem times_unit (a b : Word D m) (i j : Word D n) :
    times (Matrix.single a b 1) (Matrix.single i j 1) =
    Matrix.single (Fin.appendEquiv m n (a,i)) (Fin.appendEquiv m n (b,j)) 1 := by
  ext x y : 1
  obtain ⟨x,rfl⟩ := (Fin.appendEquiv m n).surjective x
  obtain ⟨y,rfl⟩ := (Fin.appendEquiv m n).surjective y
  rw [times_apply]
  simp only [Matrix.single_apply, Equiv.apply_eq_iff_eq]
  split_ifs <;> simp_all <;> grind

def independent (U : Table (Word D m)) (V : Table (Word D n))
    (S : Table (Word D (m+n))) : Prop :=
  ∀ X Y, operate S (times X Y) = times (operate U X) (operate V Y)

theorem split_iff (U : Table (Word D m)) (V : Table (Word D n)) (S : Table (Word D (m+n))) :
    independent U V S ↔ splitEntries U V S := by
  constructor
  · intro h x y
    let a := Fin.appendEquiv m n (x.a,y.a)
    let b := Fin.appendEquiv m n (x.b,y.b)
    have e := h (Matrix.single x.i x.j 1) (Matrix.single y.i y.j 1)
    rw [times_unit] at e
    have f := congrArg (fun Z : Mat (Word D (m+n)) => Z a b) e
    dsimp only [a,b] at f
    rw [times_apply,operate_unit,operate_unit,operate_unit] at f
    exact f
  · intro h X Y
    ext a b : 1
    let e := Fin.appendEquiv (α := D) m n
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    have f (i j : Word D m × Word D n) :
        S ⟨e a,e b,e i,e j⟩ = U ⟨a.1,b.1,i.1,j.1⟩ * V ⟨a.2,b.2,i.2,j.2⟩ :=
      h ⟨a.1,b.1,i.1,j.1⟩ ⟨a.2,b.2,i.2,j.2⟩
    change operate S (times X Y) (e a) (e b) = _
    rw [show times (operate U X) (operate V Y) (e a) (e b) = _ from times_apply _ _ a b]
    rw [operate_entry,operate_entry,operate_entry, ← Equiv.sum_comp e, sum_mul]
    have reindex (g : Word D (m+n) → ℂ) : ∑ j, g j = ∑ j, g (e j) := (Equiv.sum_comp e g).symm
    simp_rw [reindex]
    simp only [f,show ∀ i j, times X Y (e i) (e j) = _ from times_apply X Y,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    ring

structure Family (T : Table D) (S : Chain D) : Prop where
  first : S 1 = power T 1
  compose : ∀ m n, 0 < m → 0 < n → independent (S m) (S n) (S (m+n))

theorem family_iff (T : Table D) (S : Chain D) :
    Family T S ↔ ∀ k, 0 < k → S k = power T k := by
  constructor
  · intro h k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h0 : k = 0
      · subst k; exact h.first
      have he := (split_iff _ _ _).mp (h.compose k 1 (by omega) (by decide))
      rw [ih (by omega),h.first] at he
      funext z
      obtain ⟨x,y,rfl⟩ := join_surjective (m := k) (n := 1) z
      exact (he x y).trans (split_power T k 1 x y).symm
  · intro h
    refine ⟨h 1 (by decide),fun m n hm hn => ?_⟩
    rw [h _ hm,h _ hn,h _ (by omega : 0 < m+n),split_iff]
    exact split_power T m n

theorem classify_family {r : ℕ} {T : Table (Fin (r+2))} {S : Chain (Fin (r+2))}
    (h : Channel T) (f : Family T S) :
    (∀ k, 0 < k → ∀ g : Marked.localGroup r k, Covariant (S k) (Marked.induced g)) ↔
      ∃! e, ∀ k, 0 < k → S k = standard (Word (Fin (r+2)) k) e := by
  have p := (family_iff _ _).mp f
  have ht := (Marked.marked_classification h).2.2
  constructor
  · intro g
    have a : Marked.Respects T := by
      intro k hk w
      rw [← p k hk]
      exact g k hk w
    obtain ⟨e,he⟩ := ht.mp a
    have he' (k : ℕ) (hk : 0 < k) : S k = standard (Word (Fin (r+2)) k) e := by
      rw [p k hk,he,standard_power]
    refine ⟨e,he',fun j hj => ?_⟩
    exact four_distinct ((hj 1 (by decide)).symm.trans (he' 1 (by decide)))
  · rintro ⟨e,he,_⟩ k hk g
    rw [he _ hk]
    exact standard_covariant e _

end FourChannels
