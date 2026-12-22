module

public import UnaryHeights.Comparison.Functor

@[expose] public section

noncomputable section
namespace RankComparison
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.BasisTensorProductTheory Function
open IntegralRealization.Balance
open RankConstruction (Query)

theorem degree_generator (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Algebra (ZMod p) L]
    [IsAlgClosed L] (d : ℕ) (hd : 0 < d) : ∃ b : L, ∀ n : ℕ, b^(p^n) = b ↔ d ∣ n := by
  let K := GaloisField p d
  let φ : K →ₐ[ZMod p] L := IsAlgClosed.lift
  let F := FiniteField.frobeniusAlgHom (ZMod p) K
  obtain ⟨a,gen⟩ := Field.exists_primitive_element (ZMod p) K
  have top : Algebra.adjoin (ZMod p) ({a} : Set K) = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff (F := ZMod p)).mp gen
  have val (n : ℕ) : (F^n) a = a^(p^n) := by
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ',F,ZMod.card,← pow_mul,
        show (FiniteField.frobeniusAlgHom (ZMod p) K ^ n) a = _ from ih, mul_comm p]
  have order : orderOf F = d := (FiniteField.orderOf_frobeniusAlgHom (ZMod p) K).trans
    (GaloisField.finrank p hd.ne')
  refine ⟨φ a,fun n => ?_⟩
  rw [← map_pow,(show Injective φ from φ.injective).eq_iff,← val]
  conv_rhs => rw [← order,orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h
    apply AlgHom.ext_of_adjoin_eq_top top
    rintro z (rfl : z = a)
    exact h
  · intro h
    rw [h]
    rfl

variable {A : ArithmeticGaussianGeometry} {p : Nat.Primes} {i : Type} [Fintype i]
abbrev Frob (A : ArithmeticGaussianGeometry) (p : Nat.Primes) := Twist A p (fun a => a ^ p.val)

-- The graph of a scalar is a finite query with no equations.
def column (a : AlgebraicClosureZMod p) : Matrix Bool Unit (AlgebraicClosureZMod p) :=
  Matrix.of (fun b _ => if b then a else 1)

def line (A : ArithmeticGaussianGeometry) (a : AlgebraicClosureZMod p) : Layer A p Bool :=
  Sub.map (column a) (⊤ : Layer A p Unit)
def lineQuery (A : ArithmeticGaussianGeometry) (a : AlgebraicClosureZMod p) : Query A p Bool :=
  {vars := Unit,eqs := Unit,space := ⊤,eqn := 0,out := column a}

theorem value_line (a : AlgebraicClosureZMod p) : (lineQuery A a).value = line A a := by
  change Sub.map (column a) (A.red p (⊤ : A.M.Sub Unit) ⊓ Sub.comap (0 : Matrix Unit Unit (AlgebraicClosureZMod p)) ⊥) = _
  rw [A.red_eq_top,Sub.comap_submodule_eq_top,inf_top_eq]
  rfl

theorem slope : Injective (line A (p := p)) := by
  have pos : ∃ v : (A.res p).M.W, v ≠ 0 := by
    by_contra! all_zero
    have collapse : (⊤ : Layer A p Unit) = ⊥ :=
      bot_unique (fun x _ => funext fun i => all_zero (x i))
    have m : FiniteMassSubmoduleSystem.rank (M := (A.res p).M) (⊤ : Layer A p Unit) = 1 := (A.res p).mass
    rw [collapse,FiniteMassSubmoduleSystem.rank_bot] at m
    exact zero_ne_one m
  obtain ⟨v,hv⟩ := pos
  intro a b eq
  let x := fun _ : Unit => v
  have mem : arithmeticAction _ (column a) x ∈ (line A a).val := ⟨x,Submodule.mem_top,rfl⟩
  rw [eq] at mem
  obtain ⟨y,_,e⟩ := mem
  have k : y () = v := by simpa [arithmetic_action_eq_sum,column,x] using congrFun e false
  have r : b • v = a • v := by simpa [arithmetic_action_eq_sum,column,x,k] using congrFun e true
  exact smul_left_injective _ hv r.symm

theorem line_iter (a : Frob A p) (b : AlgebraicClosureZMod p) (n : ℕ) :
    (a.run Bool)^[n] (line A b) = line A (b ^ (p.val ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,line,a.image,OrderIso.map_top,line]
    congr 1
    ext k j
    cases k <;> simp [column,pow_succ,pow_mul]

theorem all_degrees (a : Frob A p) (d : ℕ) (hd : 0 < d) :
    ∃ b : AlgebraicClosureZMod p, minimalPeriod (a.run Bool) (lineQuery A b).value = d := by
  let _ : Fact p.val.Prime := ⟨p.2⟩
  obtain ⟨b,hb⟩ := degree_generator p.val (AlgebraicClosureZMod p) d hd
  refine ⟨b,?_⟩
  rw [value_line]
  have iff (n : ℕ) : minimalPeriod (a.run Bool) (line A b) ∣ n ↔ d ∣ n := by
    rw [← isPeriodicPt_iff_minimalPeriod_dvd,IsPeriodicPt,IsFixedPt,line_iter,slope.eq_iff,hb]
  exact Nat.dvd_antisymm ((iff d).mpr dvd_rfl) ((iff _).mp dvd_rfl)

def conjugate (q : Query A p i) (n : ℕ) : Query A p i :=
  {q with out := q.out.map (· ^ (p.val ^ n)),eqn := q.eqn.map (· ^ (p.val ^ n))}

theorem periodic (a : Frob A p) (q : Query A p i) : 0 < minimalPeriod (a.run i) q.value := by
  have it (n : ℕ) : (a.run i)^[n] q.value = (conjugate q n).value := by
    induction n with
    | zero => simp [conjugate]
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,twist_query]
      simp [conjugate,Query.value,pow_succ,← pow_mul,Matrix.map_map,Function.comp_def]
      rfl
  obtain ⟨d,hd,e⟩ := IntegralRealization.Orbits.matrix_period (Matrix.fromRows q.out q.eqn)
  have t : q.out.map (· ^ (p.val ^ d)) = q.out := by ext k j; exact e (.inl k) j
  have r : q.eqn.map (· ^ (p.val ^ d)) = q.eqn := by ext k j; exact e (.inr k) j
  apply IsPeriodicPt.minimalPeriod_pos hd
  change (a.run i)^[d] q.value = _
  rw [it,conjugate,t,r]

end RankComparison
