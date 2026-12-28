module

public import FeedbackLoss.Rank

@[expose] public section
noncomputable section
namespace FeedbackLoss

variable {F X Y U : Type*} [AddCommGroup F] [AddCommGroup X]
    [AddCommGroup Y] [AddCommGroup U]

theorem representative (K : AddSubgroup F) (t : F →+ U)
    (onto : ∀ u, ∃ x ∈ K, t x = u)
    (one : ∀ x ∈ K, t x = 0 → x = 0) (v : F) :
    ∃! w, v - w ∈ K ∧ t w = 0 := by
  obtain ⟨z, hz, val⟩ := onto (t v)
  refine ⟨v-z, ⟨by simpa using hz, by simp [val]⟩, ?_⟩
  rintro y ⟨diff, hy⟩
  have h := one ((v-y)-z) (K.sub_mem diff hz) (by simp [val, hy])
  rw [← sub_eq_zero.mp h]
  abel

def corner_relation (K : AddSubgroup F) (p : F ≃+ X) (q : F ≃+ Y)
    (x : X) (y : Y) : Prop := p.symm x - q.symm y ∈ K

theorem corner_reverse (K : AddSubgroup F) (p : F ≃+ X) (q : F ≃+ Y)
    (x : X) (y : Y) : corner_relation K p q x y ↔ corner_relation K q p y x := by
  unfold corner_relation
  rw [← K.neg_mem_iff, neg_sub]

theorem unique_cell (K : AddSubgroup F) (p : F ≃+ X) (q : F ≃+ Y)
    (r : Y →+ U) (onto : ∀ u, ∃ w ∈ K, r (q w) = u)
    (one : ∀ w ∈ K, r (q w) = 0 → w = 0) (x : X) :
    ∃! y, corner_relation K p q x y ∧ r y = 0 := by
  obtain ⟨w, hw, unique⟩ := representative K (r.comp q.toAddMonoidHom) onto one (p.symm x)
  refine ⟨q w, ⟨by simpa [corner_relation] using hw.1, hw.2⟩, ?_⟩
  rintro y ⟨hy, h0⟩
  have same : q.symm y = w := unique _ ⟨hy, by simpa using h0⟩
  exact (q.symm_apply_eq.mp same)

theorem quotient_linear (K : AddSubgroup F) (p : F ≃+ X) (q : F ≃+ Y)
    {x u : X} {y v : Y} (a : corner_relation K p q x y)
    (b : corner_relation K p q u v) : corner_relation K p q (x + u) (y + v) := by
  unfold corner_relation at *
  rw [map_add, map_add, add_sub_add_comm]
  exact K.add_mem a b

theorem graph_overlap {E G : Type*} [AddCommGroup E] [AddCommGroup G]
    (P : E ≃+ E) (Q : G ≃+ G) (T : E ≃+ G) (x : E)
    (fixed_input : P x = x) (fixed_output : Q (T x) = T x) :
    ((P.symm.trans T).trans Q) x = T x := by
  have hx : P.symm x = x := P.symm_apply_eq.mpr fixed_input.symm
  simp [hx, fixed_output]

theorem linear_gate {E G : Type*} [AddCommGroup E] [AddCommGroup G]
    (T : E ≃+ G) (x : E) (y : G) :
    ∃! a : E × E, (a.1 + a.2, T a.1) = (x,y) := by
  refine ⟨(T.symm y, x - T.symm y), by simp, ?_⟩
  rintro ⟨b,c⟩ h
  change (b+c, T b) = (x,y) at h
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  subst x
  subst y
  simp

end FeedbackLoss
