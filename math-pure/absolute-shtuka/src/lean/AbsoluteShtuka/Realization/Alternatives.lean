module

-- Alternative presentations of the arithmetic data.
public import AbsoluteShtuka.Realization.Assembly

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Construction
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem Arithmetic.AllDegreesForm
open AbsoluteShtuka.Ranks.Hull
open AbsoluteShtuka.Ranks (amplify FixedRanks same_profile symmetry)

abbrev Mask := Nat.Primes → Bool
abbrev Packet (p : Nat.Primes) := ResidueData seed.massRep (chart seed p).specializationData (AlgebraicClosureZMod p)

def select (p : Nat.Primes) : Bool → Packet p
  | false => residueData omega p
  | true => residueData (amplify omega) p

def family (s : Mask) : ArithmeticGaussianGeometry :=
  assemble seed (chart seed) (fun p => select p (s p))

theorem common (s : Mask) : (family s).toGaussianGeometry = omega.toGaussianGeometry ∧ (family s).pl = omega.pl :=
  ⟨rfl, rfl⟩

def testRank {p : Nat.Primes} (r : Packet p) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (AlgebraicClosureZMod p)) (S : omega.M.Sub ι) :=
  rank (M := r.res.M) ((r.red S).map t)

theorem same_rank (s : Mask) (p : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (AlgebraicClosureZMod p)) (S : omega.M.Sub ι) :
    rank (M := ((family s).res p).M) (((family s).red p S).map t) =
    rank (M := (omega.res p).M) ((omega.red p S).map t) := by
  change testRank (select p (s p)) t S = _
  cases s p
  · rfl
  · exact same_profile omega p t S

theorem family_frobenius (s : Mask) : FixedRanks (family s) :=
  fun p _ _ _ _ t S => (same_rank s p _ S).trans
    ((frobenius p t S).trans (same_rank s p t S).symm)

-- The dependent subspace types can be transported locally, even when
-- all the other primes carry different structures.
theorem match_at {p : Nat.Primes} {a b : Packet p} (e : a = b) :
    ∃ f : a.res.M.toSubmoduleSystem.Hom b.res.M.toSubmoduleSystem,
      SubAppCondition (M := a.res.M) (N := b.res.M) f ∧
      (∀ ι [Fintype ι] (S : omega.M.Sub ι), f.app ι (a.red S) = b.red S) ∧
      (∀ x t, f.app Unit ((a.res.F x).step t) = (b.res.F x).step t) ∧
      (∀ g ι [Fintype ι] (U : a.res.M.Sub ι),
        f.app ι ((a.res.act.hom g).app ι U) = (b.res.act.hom g).app ι (f.app ι U)) ∧
      ∀ ι [Fintype ι], Function.Surjective (f.app ι) := by
  subst b
  exact ⟨⟨fun _ _ => BoundedLatticeHom.id _, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ U => ⟨U,rfl⟩⟩

theorem agree {s t : Mask} {p : Nat.Primes} (e : s p = t p) :
    Covers (family s) (family t) p := by
  obtain ⟨f,hd,hr,hc,hm,hs⟩ := match_at (congrArg (select p) e)
  exact ⟨f, ⟨hd, fun ι _ S => ⟨S,hr ι S⟩, fun x b => ⟨x,b,hc x b⟩, fun g => ⟨g,hm g⟩⟩, hs⟩

theorem generated_iff (s : Mask) (p : Nat.Primes) : Generated (family s) p ↔ s p = false := by
  constructor
  · intro h
    by_contra! ne
    have e : s p = true := Bool.eq_true_of_not_eq_false ne
    obtain ⟨_,hf,hs⟩ := agree (s := s) (t := fun _ => true) (p := p) e
    exact no_symmetry (amplify omega) p (transports hf hs h) (symmetry omega p)
  · intro e
    obtain ⟨_,hf,hs⟩ := agree (s := fun _ => false) (t := s) (p := p) e.symm
    exact transports hf hs (generated p)

theorem obstruction {s t : Mask} {p : Nat.Primes} (hs : s p = false) (ht : t p = true) :
    ¬Covers (family s) (family t) p := by
  rintro ⟨_,hf,sur⟩
  have e := (generated_iff t p).mp (transports hf sur ((generated_iff s p).mpr hs))
  exact Bool.false_ne_true (e.symm.trans ht)

theorem recover (s t : Mask) :
    (∀ p, Covers (family s) (family t) p ∧ Covers (family t) (family s) p) ↔ s = t := by
  refine ⟨fun h => ?_, by rintro rfl p; exact ⟨agree rfl,agree rfl⟩⟩
  funext p
  cases hs : s p <;> cases ht : t p
  · rfl
  · exact (obstruction hs ht (h p).1).elim
  · exact (obstruction ht hs (h p).2).elim
  · rfl

theorem injective : Function.Injective family := by
  intro s t e
  apply (recover s t).mp
  rw [e]
  intro p
  exact ⟨agree rfl, agree rfl⟩

theorem unique_generated (s : Mask) : (∀ p, Generated (family s) p) ↔ s = fun _ => false := by
  simp only [generated_iff, funext_iff]

#print axioms family
#print axioms same_rank
#print axioms family_frobenius
#print axioms generated_iff
#print axioms obstruction
#print axioms recover
#print axioms injective
#print axioms unique_generated
end AbsoluteShtuka.Construction
