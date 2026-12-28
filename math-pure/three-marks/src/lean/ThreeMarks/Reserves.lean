module

public import ThreeMarks.Rank

@[expose] public section
noncomputable section
namespace ThreeMarks

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]


def lineReserve (A B C : L) : ℝ := val (A ⊔ (B ⊔ C)) - val (B ⊔ C)

def planeReserve (A B C : L) : ℝ := val (B ⊓ C) - val (A ⊓ (B ⊓ C))

def triangle (A B C : L) : ℝ := val (A ⊓ (B ⊔ C)) - val ((A ⊓ B) ⊔ (A ⊓ C))

theorem triangle_nonneg (A B C : L) : 0 ≤ triangle A B C := by
  apply sub_nonneg.mpr
  exact strict.monotone (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))

theorem reserve_identity (A B C : L) :
    lineReserve A B C + lineReserve B A C + lineReserve C A B +
    planeReserve A B C + planeReserve B A C + planeReserve C A B +
    2 * triangle A B C = val (A ⊔ (B ⊔ C)) - val (A ⊓ (B ⊓ C)) := by
  unfold lineReserve planeReserve triangle
  have r := val_sup_add_val_inf (A ⊓ B) (A ⊓ C)
  rw [show (A ⊓ B) ⊓ (A ⊓ C) = A ⊓ (B ⊓ C) by
    calc (A ⊓ B) ⊓ (A ⊓ C) = (A ⊓ A) ⊓ (B ⊓ C) := by ac_rfl
         _ = A ⊓ (B ⊓ C) := by rw [inf_idem]] at r
  rw [show B ⊔ (A ⊔ C) = A ⊔ (B ⊔ C) by ac_rfl,
      show C ⊔ (A ⊔ B) = A ⊔ (B ⊔ C) by ac_rfl,
      show B ⊓ (A ⊓ C) = A ⊓ (B ⊓ C) by ac_rfl,
      show C ⊓ (A ⊓ B) = A ⊓ (B ⊓ C) by ac_rfl]
  linarith [val_sup_add_val_inf A B,val_sup_add_val_inf A C,
    val_sup_add_val_inf B C,val_sup_add_val_inf A (B ⊔ C)]

theorem separate_maxima (A B C : L) (r s : ℝ)
    (cap : val (A ⊔ (B ⊔ C)) - val (A ⊓ (B ⊓ C)) ≤ 1)
    (la : r ≤ lineReserve A B C) (lb : r ≤ lineReserve B A C)
    (lc : r ≤ lineReserve C A B)
    (pa : s ≤ planeReserve A B C) (pb : s ≤ planeReserve B A C)
    (pc : s ≤ planeReserve C A B) : r + s ≤ 1 / 3 := by
  linarith [reserve_identity A B C,triangle_nonneg A B C]

theorem room_left (r s : ℝ) : r + s ≤ 1/3 ↔ 0 ≤ 1-3*r-3*s := by
  constructor <;> intro h <;> linarith

theorem quantile_cut (s : ℕ → ℝ) (h : Antitone s) (u : ℝ) (k : ℕ) :
    u < s k ↔ ∀ j ≤ k, u < s j := by
  exact ⟨fun a _ b => a.trans_le (h b),fun a => a k le_rfl⟩

theorem finite_past (s : ℕ → ℝ)
    (h : Filter.Tendsto s Filter.atTop (nhds 0)) (u : ℝ) (pos : 0 < u) :
    {k | u < s k}.Finite := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds pos))
  apply (Set.finite_Iio n).subset
  intro i hi
  change u < s i at hi
  exact lt_of_not_ge (fun hni => hi.not_ge (le_of_lt (hn i hni)))

end ThreeMarks
