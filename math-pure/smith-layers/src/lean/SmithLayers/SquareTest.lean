module

public import SmithLayers.PrimeTests

@[expose] public section

noncomputable section
namespace SmithLayers.Controls

open SmithLayers.Integral SmithLayers.Measure Matrix
variable {B E : Type} [Fintype B] (p : Nat.Primes) (M : Matrix E B ℤ)
open ArithmeticProofFramework

theorem killed_part (u : Fix (p.val^2) M) :
    u ∈ (projection p M).ker ↔ p.val • u = 0 := by
  have e : reduce (p.val^2) ((p.val : ℤ) • reps u.val) = p.val • u.val := by
    funext i
    simp [reduce,reps,Pi.smul_apply]
  rw [AddMonoidHom.mem_ker,← Subtype.val_inj,← Subtype.val_inj (a:=p.val • u)]
  change reduce p.val (reps u.val) = 0 ↔ p.val • u.val = 0
  rw [← e,shift_zero]

variable {D F P : Type} [Fintype D] (L : Matrix F D ℤ)

theorem transport (a : Fix (p.val^2) M ≃+ Fix (p.val^2) L) :
    Nat.card (Fix p.val M) = Nat.card (Fix p.val L) := by
  have t : (projection p M).ker ≃ (projection p L).ker :=
    Equiv.subtypeEquiv a.toEquiv (by
      intro u
      rw [killed_part,killed_part]
      change p.val • u = 0 ↔ p.val • a u = 0
      rw [← map_nsmul,← a.map_zero,a.injective.eq_iff])
  exact Nat.card_congr (((Equiv.ofBijective _ (insertion_bijective p M)).trans t).trans
    (Equiv.ofBijective _ (insertion_bijective p L)).symm)

/-- The actual changes of basis need only be given at precision two. -/
def solved (P : Type) :=
  ∃ (e : (B → ZMod (p.val^2)) ≃+ ((P → ZMod (p.val^2)) × (D → ZMod (p.val^2))))
    (f : (E → ZMod (p.val^2)) ≃+ ((P → ZMod (p.val^2)) × (F → ZMod (p.val^2)))),
      ∀ x, f (act M x) = ((e x).1,act ((p.val : ℤ) • L) (e x).2)

theorem solved_kernels (a : solved p M L P) :
    Nonempty (Fix (p.val^2) M ≃+ Fix (p.val^2) ((p.val : ℤ) • L)) := by
  obtain ⟨e,f,h⟩ := a
  let N := (p.val : ℤ) • L
  have t (x : B → ZMod (p.val^2)) :
      x ∈ Fix (p.val^2) M ↔ (e x).1 = 0 ∧ (e x).2 ∈ Fix (p.val^2) N := by
    change act M x = 0 ↔ (e x).1 = 0 ∧ act N (e x).2 = 0
    rw [← f.injective.eq_iff,f.map_zero,h,Prod.mk_eq_zero]
  refine ⟨⟨⟨fun x => ⟨(e x.val).2,((t _).mp x.property).2⟩,
    fun y => ⟨e.symm (0,y.val),(t _).mpr (by rw [e.apply_symm_apply];exact ⟨rfl,y.property⟩)⟩,
    ?_,?_⟩,?_⟩⟩
  · intro x
    exact Subtype.ext (e.injective ((e.apply_symm_apply _).trans
      (Prod.ext ((t _).mp x.property).1.symm rfl)))
  · intro y
    exact Subtype.ext (congrArg Prod.snd (e.apply_symm_apply (0,y.val)))
  intro x y
  exact Subtype.ext (congrArg Prod.snd (map_add e x.val y.val))

theorem rank_after_clearing [Fintype E] [Fintype F] [DecidableEq B] [DecidableEq D]
    {q : B → ℤ} (s : Smith M q) (a : solved p M L P) :
    (intMatrixCast (ZMod p.val) L).rank =
      (Finset.univ.filter (fun x => padicValInt p.val (q x) = 1)).card := by
  apply Nat.pow_right_injective p.2.two_le
  dsimp only
  rw [← divided_rank p L, ← beta_range p M s]
  obtain ⟨f⟩ := solved_kernels p M L a
  have u := counting p M
  rw [transport p M _ f,Nat.card_congr f.toEquiv] at u
  have l : 0 < Nat.card (Fix (p.val^2) ((p.val : ℤ) • L)) := by
    rw [fix_count]
    exact pow_pos p.2.pos _
  exact Nat.eq_of_mul_eq_mul_left l ((counting p _).trans u.symm)

end SmithLayers.Controls
