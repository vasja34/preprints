import SplitArithmetic.Index

/-! Ring expressions in one operator reduce to two coefficients.
An expression is evaluated at the same starting class throughout. -/
namespace SplitArithmetic

inductive Generated (T : Op) : Op → Prop
  | constantMap (n : ℤ) : Generated T (scalar n)
  | generator : Generated T T
  | add {A B} (a : Generated T A) (b : Generated T B) :
      Generated T ⟨A.a+B.a,A.b+B.b,A.c+B.c,A.d+B.d⟩
  | multiply {A B} (a : Generated T A) (b : Generated T B) :
      Generated T (compose A B)

theorem normal_form {T A : Op} : Generated T A ↔ ∃ r s, A = mix T r s := by
  constructor
  · intro h
    induction h with
    | constantMap n => exact ⟨n, 0, by simp [scalar, mix]⟩
    | generator => exact ⟨0,1, by simp [mix]⟩
    | add _ _ h k =>
      obtain ⟨r,s,rfl⟩ := h
      obtain ⟨u,v,rfl⟩ := k
      exact ⟨r+u, s+v, by apply op_ext <;> simp [mix] <;> ring⟩
    | multiply _ _ h k =>
      obtain ⟨r,s,rfl⟩ := h
      obtain ⟨u,v,rfl⟩ := k
      exact ⟨_, _, combination T r s u v⟩
  rintro ⟨r,s,rfl⟩
  have h : Generated T _ :=
    Generated.add (.constantMap r) (.multiply (.constantMap s) .generator)
  simpa [scalar, compose, mix] using h

theorem commute_order {T A B : Op} (h : Generated T A) (g : Generated T B) :
    compose A B = compose B A := by
  obtain ⟨r,s,rfl⟩ := normal_form.mp h
  obtain ⟨u,v,rfl⟩ := normal_form.mp g
  rw [combination, combination]
  congr 1 <;> ring

theorem generated_permitted {T A : Op} {m : ℤ} (h : permitted m T) (g : Generated T A) :
    permitted m A := by
  obtain ⟨r,s,rfl⟩ := normal_form.mp g
  exact mix_closed h _ _

theorem generating_class {T : Op} {v : Plane} (b : T.b ≠ 0) :
    reachAll T v ↔ ∀ x, ∃! A, Generated T A ∧ act A v = x := by
  constructor
  · rintro ⟨i,s⟩ x
    obtain ⟨⟨r,t⟩,g⟩ := s x
    refine ⟨mix T r t, ⟨normal_form.mpr ⟨r,t,rfl⟩,g⟩, ?_⟩
    rintro A ⟨h,e⟩
    obtain ⟨u,w,rfl⟩ := normal_form.mp h
    have k : (u,w) = (r,t) := i (e.trans g.symm)
    have eq := Prod.mk.inj k
    rw [eq.1,eq.2]
  intro h
  constructor
  · rintro ⟨r,s⟩ ⟨u,w⟩ e
    have p := ExistsUnique.unique (h (act (mix T u w) v))
      (y₁ := mix T r s) ⟨normal_form.mpr ⟨_,_,rfl⟩,e⟩
      (y₂ := mix T u w) ⟨normal_form.mpr ⟨_,_,rfl⟩,rfl⟩
    exact Prod.mk.injEq _ _ _ _ |>.mpr ((coefficients b _ _ _ _).mp p)
  intro x
  obtain ⟨A,⟨g,e⟩,_⟩ := h x
  obtain ⟨r,s,rfl⟩ := normal_form.mp g
  exact ⟨(r,s),e⟩

def Transport (T : Op) (v : Plane) (μ : ProductLaw) :=
  ∀ A, Generated T A → ∀ x, μ (act A v) x = act A x

theorem transport {T : Op} {v : Plane} (h : reachAll T v) (b : T.b ≠ 0) :
    ∃! μ, Transport T v μ := by
  choose F hF using fun x => ((generating_class b).mp h x).exists
  refine ⟨fun a x => act (F a) x, ?_, ?_⟩
  · intro A g x
    have p := ((generating_class b).mp h (act A v)).unique (hF _) ⟨g,rfl⟩
    exact congrArg (fun B => act B x) p
  intro μ e
  funext a x
  exact (congrArg (fun y => μ y x) (hF a).2.symm).trans (e _ (hF a).1 x)

theorem transport_laws {T : Op} {v : Plane} {μ : ProductLaw}
    (h : reachAll T v) (b : T.b ≠ 0) (g : Transport T v μ) :
    (∀ x, μ v x = x) ∧ (∀ x y, μ x y = μ y x) ∧
    (∀ x y z, μ (μ x y) z = μ x (μ y z)) := by
  have u := (generating_class b).mp h
  refine ⟨fun x => ?_, ?_, ?_⟩
  · simpa [act_scalar] using g _ (.constantMap 1) x
  · intro x y
    obtain ⟨A,⟨ha,rfl⟩,_⟩ := u x
    obtain ⟨B,⟨hb,rfl⟩,_⟩ := u y
    rw [g _ ha, g _ hb, ← act_compose, commute_order ha hb, act_compose]
  intro x y z
  obtain ⟨A,⟨ha,rfl⟩,_⟩ := u x
  obtain ⟨B,⟨hb,rfl⟩,_⟩ := u y
  rw [g _ ha, ← act_compose, g _ (.multiply ha hb), act_compose, g _ ha, g _ hb]

theorem strict_transport {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : ArrayZ ι} {q : Label ι} {m : ℤ} (s : Sheet P) (f : Frame P q m)
    {T : Op} {v : Plane} {μ : ProductLaw} (a : permitted m T)
    (h : reachAll T v) (b : T.b ≠ 0) (g : Transport T v μ) :
    ∀ x, Strict P q (μ x) ∧ Strict P q (fun y => μ y x) := by
  intro x
  have hs : Strict P q (μ x) := by
    obtain ⟨A,⟨ha,rfl⟩,_⟩ := (generating_class b).mp h x
    rw [funext (g A ha)]
    exact (action_test s f _).mpr (generated_permitted a ha)
  have eq : (fun y => μ y x) = μ x := funext fun y => (transport_laws h b g).2.1 y x
  exact ⟨hs, eq.symm ▸ hs⟩

end SplitArithmetic
