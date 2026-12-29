module

public import HiddenDimension.Step

@[expose] public section

namespace Opposite
open Module Submodule FlagRanks
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
   {r n : ℕ} {X D : ℕ → Submodule K V}

/-- Adjacent inclusions are enough, including repeated levels. -/
def Prescribed (n : ℕ) (X D : ℕ → Submodule K V) : Prop :=
  X 0 = ⊤ ∧ X n = ⊥ ∧ D 0 = ⊥ ∧ D n = ⊤ ∧
  (∀ j, j < n → X (j+1) ≤ X j ∧ D j ≤ D (j+1)) ∧
  (∀ j, j ≤ n → Disjoint (D j) (X j))

def Realizes (n : ℕ) (X D : ℕ → Submodule K V)
    (Y : ℕ → Fin r → Submodule K V) : Prop :=
  (∀ j, j < n → ∀ i, Y j i ≤ Y (j+1) i) ∧
  (∀ j, j ≤ n → (∀ i, IsCompl (X j) (Y j i)) ∧ (⨅ i, Y j i) = D j)

noncomputable def capacity (r : ℕ) (n : ℕ) (X D : ℕ → Submodule K V) : Prop :=
  ∀ j, j < n → finrank K (D (j+1)) ≤
     finrank K (D j) + r * (finrank K (X j) - finrank K (X (j+1)))

variable [FiniteDimensional K V]

theorem growth (Z Y : Fin r → Submodule K V) (h : ∀ i, Z i ≤ Y i)
    (s : Finset (Fin r)) :
    FlagRanks.rank (⨅ i ∈ s, Y i) - FlagRanks.rank (⨅ i ∈ s, Z i) ≤
       ∑ i ∈ s, (FlagRanks.rank (Y i) - FlagRanks.rank (Z i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have q : (⨅ i ∈ s, Z i) ≤ (⨅ i ∈ s, Y i) :=
      iInf_mono (fun i => iInf_mono (fun _ => h i))
    rw [Finset.iInf_insert,Finset.iInf_insert,Finset.sum_insert ha]
    exact (common_step (h a) q).trans (by gcongr)

theorem necessary (p : Prescribed n X D) {Y : ℕ → Fin r → Submodule K V}
    (a : Realizes n X D Y) : capacity r n X D := by
  intro j hj
  obtain ⟨s,f⟩ := a.2 j (by omega)
  obtain ⟨t,g⟩ := a.2 (j+1) hj
  have e (i : Fin r) : FlagRanks.rank (Y (j+1) i) - FlagRanks.rank (Y j i) =
      ((finrank K (X j) - finrank K (X (j+1)) : ℕ) : ℤ) := by
    have x := Submodule.finrank_mono (p.2.2.2.2.1 j hj).1
    rw [Nat.cast_sub x]
    unfold FlagRanks.rank
    have h₁ := Submodule.finrank_add_eq_of_isCompl (s i)
    have h₂ := Submodule.finrank_add_eq_of_isCompl (t i)
    omega
  have u := growth _ _ (a.1 j hj) Finset.univ
  simp only [Finset.mem_univ,iInf_true,g,f,e,Finset.sum_const,Finset.card_univ,
             Fintype.card_fin,nsmul_eq_mul] at u
  unfold FlagRanks.rank at u
  have v := sub_le_iff_le_add'.mp u
  exact_mod_cast v

theorem fill (hr : 0 < r) (p : Prescribed n X D) (c : capacity r n X D)
    (m : ℕ) (hm : m ≤ n) (Y : Fin r → Submodule K V)
    (h : ∀ i, IsCompl (X m) (Y i)) (q : (⨅ i, Y i) = D m) :
    ∃ F : ℕ → Fin r → Submodule K V, Realizes m X D F ∧ F m = Y := by
  induction m generalizing Y with
  | zero => exact ⟨fun _ => Y,⟨fun j hj => by omega,fun j hj => by
      have e : j = 0 := by omega
      subst j
      exact ⟨h,q⟩⟩,rfl⟩
  | succ m ih =>
    obtain ⟨hx,hd⟩ := p.2.2.2.2.1 m hm
    obtain ⟨Z,le,hz,z⟩ := descend hr Y hx h q hd (p.2.2.2.2.2 m (by omega)) (c m hm)
    obtain ⟨F,a,f⟩ := ih (by omega) Z hz z
    let G := fun i => if i ≤ m then F i else Y
    refine ⟨G,⟨?_,?_⟩,by simp [G]⟩
    · intro j hj i
      by_cases lt : j < m
      · simpa [G,show j ≤ m by omega,show j+1 ≤ m from lt] using a.1 j lt i
      · have b : j = m := by omega
        subst j
        simpa [G,f] using le i
    · intro j hj
      by_cases b : j ≤ m
      · simpa [G,b] using a.2 j b
      · have w : j = m+1 := by omega
        subst j
        simp only [G,ite_eq_right b]
        exact ⟨h,q⟩

theorem simultaneous (hr : 0 < r) (p : Prescribed n X D) :
    (∃ Y : ℕ → Fin r → Submodule K V, Realizes n X D Y) ↔ capacity r n X D := by
  refine ⟨fun ⟨_,a⟩ => necessary p a, fun c => ?_⟩
  have h (i : Fin r) : IsCompl (X n) (⊤ : Submodule K V) :=
    p.2.1.symm ▸ isCompl_bot_top
  have g : (⨅ _i : Fin r, (⊤ : Submodule K V)) = D n := by simp [p.2.2.2.1]
  obtain ⟨Y,a,_⟩ := fill hr p c n le_rfl (fun _ => ⊤) h g
  exact ⟨Y,a⟩

end Opposite
