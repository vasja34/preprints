import SymplecticTomography.EnergyUpper

/-! The bound 2^g for this particular prefix is attained. -/
noncomputable section
open Matrix Set

namespace SymplecticTomography.Quadratic
variable {ι : Type} [Fintype ι] [LinearOrder ι] {G H : Form ι}

theorem initial_iff (hG : G ∈ model ι) (hH : H ∈ model ι) :
    (∀ q ∈ initial ι, integerEnergy q G = integerEnergy q H) ↔
    G.toBlocks₁₁ = H.toBlocks₁₁ ∧ (∀ j, G (Iy j) (Iy j) = H (Iy j) (Iy j)) ∧
    (∀ i j, i < j → G (Ix i) (Iy j) = H (Ix i) (Iy j)) := by
  refine ⟨initial_data hG hH,?_⟩
  rintro ⟨ha,hb,hc⟩ q hq
  have hx (i j) : G (Ix i) (Ix j) = H (Ix i) (Ix j) :=
    congrArg (fun A : Sq ι => A i j) ha
  simp only [initial,schedule,List.mem_append,List.mem_map] at hq
  rcases hq with ⟨⟨⟨i,j⟩,h⟩,_,rfl⟩ | ⟨⟨⟨i,j⟩,h⟩,_,rfl⟩
  · by_cases h' : i = j <;>
      simp only [first,h',↓reduceIte,integerEnergy,real_add,real_unit,energy_add (symmetric hG.1),
        energy_add (symmetric hH.1),energy_axis,pair_axis,hx]
  · rcases (show i ≤ j from h).eq_or_lt with rfl | h'
    · simp [second,integerEnergy,hb]
    · simp only [second,ite_eq_right h'.ne,integerEnergy,real_add,real_unit,
        energy_add (symmetric hG.1),energy_add (symmetric hH.1),energy_axis,pair_axis,hx,hb,hc i j h']

def signs (b : ι → Bool) (i : ι) : ℝ := if b i then 1 else -1
def exampleFamily (b : ι → Bool) : Form ι := assemble 1 (diagonal (signs b))

theorem family_mem (b : ι → Bool) : exampleFamily b ∈ model ι :=
  assemble_model PosDef.one (diagonal_transpose _)

theorem family_injective : Function.Injective (exampleFamily (ι := ι)) := by
  intro b c h
  funext i
  have he := congrArg (fun T : Form ι => T (Ix i) (Iy i)) h
  simp [Ix,Iy,exampleFamily,assemble,signs] at he
  cases hx : b i <;> cases hy : c i <;> simp [hx,hy] at he ⊢ <;> norm_num at he

theorem family_consistent (b c : ι → Bool) :
    ∀ q ∈ initial ι, integerEnergy q (exampleFamily b) = integerEnergy q (exampleFamily c) := by
  apply (initial_iff (family_mem b) (family_mem c)).mpr
  refine ⟨rfl, fun j => ?_, fun i j h => ?_⟩
  · simp only [exampleFamily,assemble,Iy,Matrix.mul_one,diagonal_mul_diagonal,
      fromBlocks_apply₂₂,Matrix.add_apply,diagonal_apply_eq,signs]
    split_ifs <;> norm_num
  · simp [exampleFamily,assemble,Ix,Iy,h.ne]

def fibre (G : Form ι) :=
  {H ∈ model ι | ∀ q ∈ initial ι, integerEnergy q H = integerEnergy q G}

theorem fibre_bound (G : Form ι) :
    (fibre G).Finite ∧ (fibre G).ncard ≤ 2 ^ Fintype.card ι :=
  remaining (fun _ h => h.1) fun _ hx _ hy q hq => (hx.2 q hq).trans (hy.2 q hq).symm

theorem attained (b : ι → Bool) :
    (fibre (exampleFamily b)).ncard = 2 ^ Fintype.card ι := by
  have hi : range (exampleFamily (ι := ι)) ⊆ fibre (exampleFamily b) := by
    rintro _ ⟨c,rfl⟩
    exact ⟨family_mem _,family_consistent c b⟩
  apply le_antisymm (fibre_bound _).2
  have hr := ncard_le_ncard hi (fibre_bound _).1
  simpa only [ncard_range_of_injective family_injective, Nat.card_eq_fintype_card,
    Fintype.card_fun,Fintype.card_bool] using hr

end SymplecticTomography.Quadratic
