module

public import UnaryHeights.Comparison.Terms

@[expose] public section

noncomputable section
namespace RankComparison
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.FiniteMassSubmoduleSystem Filter Topology
variable (A B : ArithmeticGaussianGeometry)

def Covers (A : ArithmeticGaussianGeometry) (u : ℕ → Form Unit) := (⨆ n, ev A (u n)) = ⊤
def Refines (A B : ArithmeticGaussianGeometry) := ∀ u, Covers A u → Covers B u

theorem separate (e : Form Unit) (gap : num A e < num B e) {ε : ℝ} (he : 0 < ε) :
    ∃ u : Form Unit, num A u < ε ∧ 1 - ε < num B u := by
  let S := Set.range fun v : Form Unit => (num A v,num B v)
  have b : S ⊆ Set.Icc (0,0) (1,1) := by
    rintro _ ⟨v,rfl⟩
    exact ⟨⟨(box A v).1,(box B v).1⟩,⟨(box A v).2,(box B v).2⟩⟩
  have c : Set.MapsTo both S S ∧ Set.MapsTo either S S := by
    constructor
    · rintro _ ⟨v,rfl⟩
      obtain ⟨u,h⟩ := formulas A B v
      exact ⟨v.inf u,Prod.ext (h A (.inl rfl)).1 (h B (.inr rfl)).1⟩
    · rintro _ ⟨v,rfl⟩
      obtain ⟨u,h⟩ := formulas A B v
      exact ⟨v.sup u,Prod.ext (h A (.inl rfl)).2 (h B (.inr rfl)).2⟩
  obtain ⟨_,⟨u,rfl⟩,h⟩ := near (amplify b c.1 c.2 ⟨e,rfl⟩ gap) he
  exact ⟨u,h⟩

theorem finite_bound (u : ℕ → Form Unit) (s : Finset ℕ) :
    rank (M := A.M) (s.sup fun n => ev A (u n)) ≤ ∑ n ∈ s, num A (u n) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty,FiniteMassSubmoduleSystem.rank_bot,Finset.sum_empty,le_refl]
  | @insert n s hn ih =>
    rw [Finset.sup_insert,Finset.sum_insert hn]
    let T := s.sup fun n => ev A (u n)
    have h := rank_sup_add_rank_inf (M := A.M) (ev A (u n)) T
    have z : 0 ≤ rank (M := A.M) (ev A (u n) ⊓ T) := ENNReal.toReal_nonneg
    change rank (M := A.M) (ev A (u n) ⊔ T) ≤ rank (ev A (u n)) + _
    exact le_trans (by linarith : _ ≤ rank (ev A (u n)) + rank T) (add_le_add le_rfl ih)

-- A gap is witnessed by a countable cover whose other join even has mass ≤ 1/2.
theorem witness (e : Form Unit) (gap : num A e < num B e) :
    ∃ u, Covers B u ∧ rank (M := A.M) (⨆ n, ev A (u n)) ≤ 1/2 := by
  let d := fun n : ℕ => (1/2 : ℝ)^n / 4
  have hs : HasSum d (1/2) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).div_const 4 using 1
    norm_num
  choose u hu ku using fun n : ℕ => separate A B e gap (show 0 < d n by unfold d; positivity)
  refine ⟨u,?_,?_⟩
  · apply eq_of_le_of_rank_ge (M := B.M) le_top
    rw [show rank (⊤ : B.M.Sub Unit) = 1 from B.mass]
    have q : Tendsto (fun n => 1 - d n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hs.summable.tendsto_atTop_zero
    exact le_of_tendsto q (.of_forall fun n => (ku n).le.trans
      (strict_mono_rank.monotone (le_iSup (fun k => ev B (u k)) n)))
  · by_contra! h
    obtain ⟨s,h'⟩ := CompleteRankLattice.sup_strict_bound (L := A.M.Sub Unit) (fun n => ev A (u n)) (sub_pos.mpr h)
    rw [sub_card_eq,sub_card_eq] at h'
    have r := (finite_bound A u s).trans ((Finset.sum_le_sum (s := s)
      (fun n _ => (hu n).le)).trans ((hs.summable.sum_le_tsum s (fun n _ => by unfold d; positivity)).trans hs.tsum_eq.le))
    linarith

theorem unary_le (h : Refines A B) (e : Form Unit) : num A e ≤ num B e := by
  by_contra! g
  obtain ⟨u,c,l⟩ := witness B A e g
  have t := h u c
  unfold Covers at t
  rw [t, show rank (⊤ : B.M.Sub Unit) = 1 from B.mass] at l
  norm_num at l

end RankComparison
