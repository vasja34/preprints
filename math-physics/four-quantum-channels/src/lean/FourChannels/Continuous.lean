module

public import FourChannels.Composition

@[expose] public section
noncomputable section

namespace FourChannels
open Kind

variable {d : ℕ} {a b : Kind} {δ R : ℝ}

theorem shapes_separate {D : Type} [Nontrivial D] (e : ∀ q : Quad D, shape a q ↔ shape b q) :
    a = b := by
  obtain ⟨z,w,h⟩ := exists_pair_ne D
  have u := e ⟨z,w,z,w⟩
  have v := e ⟨z,z,w,w⟩
  have x := e ⟨z,w,z,z⟩
  cases a <;> cases b <;> simp [shape,h,Ne.symm h] at u v x ⊢

theorem split_labels (hd : 2 ≤ d) (e : a ≠ b) :
    ∃ q, (d : ℝ)⁻¹ ≤ ‖standard (Fin d) a q - standard (Fin d) b q‖ := by
  let : Nontrivial (Fin d) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; exact hd)
  have h : ¬ ∀ q : Quad (Fin d), shape a q ↔ shape b q := fun x => e (shapes_separate x)
  have lo {f : Kind} {q : Quad (Fin d)} (x : shape f q) :
      (d : ℝ)⁻¹ ≤ ‖standard (Fin d) f q‖ := by
    rw [standard_on x,Fintype.card_fin,Complex.norm_real,Real.norm_eq_abs]
    have g : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    cases f <;> simp [weight,inv_le_one_of_one_le₀ g]
  obtain ⟨q,hq⟩ := not_forall.mp h
  refine ⟨q,?_⟩
  by_cases u : shape a q
  · have v : ¬ shape b q := fun y => hq (iff_of_true u y)
    rw [standard_off v,sub_zero]
    exact lo u
  have v : shape b q := by by_contra w; exact hq (iff_of_false u w)
  rw [standard_off u,zero_sub,norm_neg]
  exact lo v

def bound (d : ℕ) (δ : ℝ) := (d : ℝ) * radius d (depth d) (loss d * δ)

theorem bound_gap (hd : 2 ≤ d) (hδ : 0 ≤ δ)
    (he : loss d * δ ≤ allowance d (depth d)) :
    0 ≤ bound d δ ∧ 2 * bound d δ < (d : ℝ)⁻¹ := by
  have b := margins hd (by unfold depth; split <;> simp)
    (mul_nonneg (loss_nonneg hd) hδ) he
  unfold bound
  have h := mul_le_mul_of_nonneg_left b.small (Nat.cast_nonneg (α := ℝ) d)
  refine ⟨mul_nonneg (by positivity) b.nonneg,?_⟩
  rw [← scale_twice]
  nlinarith only [h,congrArg (· * floorScale d) (scale_mul hd),b.positive]

def closeTo (T : Table (Fin d)) (R : ℝ) (e : Kind) : Prop :=
  ∀ q, ‖T q - standard (Fin d) e q‖ ≤ R

theorem unique_near (hd : 2 ≤ d) (hr : 2 * R < (d : ℝ)⁻¹)
    {T : Table (Fin d)} (u : closeTo T R a) (v : closeTo T R b) : a = b := by
  by_contra e
  obtain ⟨q,w⟩ := split_labels hd e
  have t := norm_sub_le_norm_sub_add_norm_sub (standard (Fin d) a q) (T q) (standard (Fin d) b q)
  rw [norm_sub_rev _ (T q)] at t
  linarith [u q,v q]

variable {X : Type} [TopologicalSpace X] [ConnectedSpace X] {T : X → Table (Fin d)}
  [NeZero d]

theorem continuous_rigidity (hd : 2 ≤ d) (h : ∀ x, Channel (T x))
    (c : ∀ q, Continuous fun x => T x q) (hδ : 0 ≤ δ)
    (he : loss d * δ ≤ allowance d (depth d)) (p : ∀ x, ErrorAtTick (T x) δ) :
    ∃! a, ∀ x, closeTo (T x) (bound d δ) a := by
  let s (a : Kind) := {x | closeTo (T x) (bound d δ) a}
  have closed (a : Kind) : IsClosed (s a) := by
    simp only [s,closeTo,Set.ofPred_forall]
    exact isClosed_iInter fun q => isClosed_le ((c q).sub continuous_const).norm continuous_const
  have cover (x : X) : ∃ a, x ∈ s a := stable_shift hd (h x) hδ he (p x)
  have uniq {x : X} {a b : Kind} (ha : x ∈ s a) (hb : x ∈ s b) : a = b :=
    unique_near hd (bound_gap hd hδ he).2 ha hb
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨a,ha⟩ := cover x
  have full : IsClopen (s a) := by
    refine ⟨closed a,?_⟩
    rw [← isClosed_compl_iff]
    have e : (s a)ᶜ = ⋃ b ∈ ({a}ᶜ : Set Kind), s b := by
      ext z
      simp only [Set.mem_compl_iff,Set.mem_iUnion,Set.mem_singleton_iff,exists_prop]
      obtain ⟨b,hb⟩ := cover z
      exact ⟨fun hz => ⟨b,fun e => hz (e ▸ hb),hb⟩,fun ⟨_,ne,v⟩ u => ne (uniq v u)⟩
    rw [e]
    exact (Set.toFinite _).isClosed_biUnion (fun b _ => closed b)
  have f := full.eq_univ ⟨x,ha⟩
  exact ⟨a,fun y => show y ∈ s a by rw [f]; trivial,fun b hb => uniq (hb x) ha⟩

theorem exact_rigidity (hd : 2 ≤ d) (h : ∀ x, Channel (T x))
    (c : ∀ q, Continuous fun x => T x q) (p : ∀ x, Passes (T x)) :
    ∃! a, ∀ x, T x = standard (Fin d) a := by
  have e := continuous_rigidity hd h c (le_refl (0 : ℝ))
    (by rw [mul_zero]; exact allowance_nonneg _ _) (fun x => Covariant.exact (p x))
  simpa [closeTo,bound,zero_radius,sub_eq_zero,funext_iff] using e

theorem escape (hd : 2 ≤ d) (h : ∀ x, Channel (T x))
    (c : ∀ q, Continuous fun x => T x q) (hδ : 0 ≤ δ)
    (he : loss d * δ ≤ allowance d (depth d)) {x y : X} (ha : T x = standard (Fin d) a)
    (hb : T y = standard (Fin d) b) (ne : a ≠ b) :
    ∃ z q, δ < ‖power (T z) (depth d) (q.map (tick d)) - power (T z) (depth d) q‖ := by
  by_contra! f
  obtain ⟨e,hu,_⟩ := continuous_rigidity hd h c hδ he f
  obtain ⟨r,g⟩ := bound_gap hd hδ he
  have ea : a = e := unique_near hd g (T := T x) (fun _ => by simpa [ha] using r) (hu x)
  have eb : b = e := unique_near hd g (T := T y) (fun _ => by simpa [hb] using r) (hu y)
  exact ne (ea.trans eb.symm)

end FourChannels
