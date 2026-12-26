module

public import SmithLayers.NextDigit

@[expose] public section

noncomputable section
namespace SmithLayers.Controls

open SmithLayers.Integral SmithLayers.Measure Matrix
variable {B E : Type} [Fintype B] (p : Nat.Primes) (M : Matrix E B ℤ)

def insertion (x : Fix p.val M) : (projection p M).ker := by
  let z := (p.val : ℤ) • reps x.val
  have t : act M (reduce (p.val^2) z) = 0 := by
    rw [reduction_action,show z = (p.val : ℤ) • reps x.val from rfl,mulVec_smul,shift_zero,← reduction_action,rep]
    exact x.property
  let u : Fix (p.val^2) M := ⟨reduce _ z,t⟩
  refine ⟨u,Subtype.ext ((down_on p M u z rfl).trans ?_)⟩
  exact (vanishes _ _).mpr ⟨_,rfl⟩

theorem insertion_bijective : Function.Bijective (insertion p M) := by
  constructor
  · intro x y e
    have h := (shift p (u:=reps x.val) (v:=reps y.val)).mp
      (congrArg (fun z => z.val.val) e)
    rw [rep,rep] at h
    exact Subtype.ext h
  · rintro ⟨v,h⟩
    have h' : reduce p.val (reps v.val) = 0 := congrArg Subtype.val
      (show projection p M v = 0 from h)
    obtain ⟨u,hu⟩ := (vanishes _ _).mp h'
    have a : act M (reduce p.val u) = 0 := by
      rw [reduction_action,← shift_zero,← mulVec_smul,← hu,← reduction_action,rep]
      exact v.property
    refine ⟨⟨reduce p.val u,a⟩,Subtype.ext (Subtype.ext ?_)⟩
    change reduce (p.val^2) ((p.val : ℤ) • reps (reduce p.val u)) = v.val
    exact ((shift p).mpr (rep _)).trans (hu ▸ rep v.val)

theorem fix_count [Fintype E] [DecidableEq B] (k : ℕ) :
    Nat.card (Fix (p.val^k) M) = p.val ^ logged p M k := by
  obtain ⟨q,g⟩ := smith_exists M
  rw [logged_eq p k g]
  exact modular_count g p k

theorem beta_range [Fintype E] [DecidableEq B] {D : Type} [Fintype D] [DecidableEq D]
    {q : D → ℤ} (g : Smith M q) :
    Nat.card (beta p M).range =
      p.val ^ (Finset.univ.filter (fun x => padicValInt p.val (q x) = 1)).card := by
  have a := (projection p M).ker.card_mul_index
  have b := (beta p M).ker.card_mul_index
  rw [AddSubgroup.index_ker,exact_lift,← Nat.card_congr
    (Equiv.ofBijective _ (insertion_bijective p M)),fix_count p M 2,logged_eq p 2 g] at a
  rw [AddSubgroup.index_ker] at b
  have c : Nat.card (Fix p.val M) = p.val ^ spectrum p q 1 := by
    have e := fix_count p M 1
    rw [logged_eq p 1 g,pow_one] at e
    exact e
  apply Nat.eq_of_mul_eq_mul_left (pow_pos p.2.pos (spectrum p q 2))
  rw [c] at a b
  rw [← a,mul_assoc,b,← pow_add,frequency_of_maxima p q 0]
  rw [show spectrum p q 0 = 0 by simp [Measure.spectrum],zero_add,pow_add,a]

end SmithLayers.Controls
