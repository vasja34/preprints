module

public import IndependentGroups.Payment

@[expose] public section
noncomputable section
namespace IndependentGroups


def fourth (a b c : Bool) := (a ^^ b) ^^ c

theorem recover_first : ∀ a b c : Bool, fourth (fourth a b c) b c = a := by decide
theorem recover_second : ∀ a b c : Bool, fourth a (fourth a b c) c = b := by decide
theorem recover_third : ∀ a b c : Bool, fourth a b (fourth a b c) = c := by decide

def form (j : Fin 7) (x : Fin 8) : Bool :=
  let d := j.val+1
  fourth (d.testBit 0 && x.val.testBit 0)
    (d.testBit 1 && x.val.testBit 1) (d.testBit 2 && x.val.testBit 2)

def rows : List (Fin 8) := [0,1,2,3,4,5,6,7]

def countPair (i j : Fin 7) (a b : Bool) :=
  (rows.filter fun x => (form i x == a) && (form j x == b)).length

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
theorem pair_uniform : ∀ i j : Fin 7, i ≠ j → ∀ a b : Bool, countPair i j a b = 2 := by
  decide

theorem nonindependent : fourth false false false ≠ true := by decide

theorem exchange_mass {p q w : ℝ} (hw : 0 < w) (eq : p*w = q*w) : p = q :=
  mul_right_cancel₀ hw.ne' eq

theorem shared_mass {ι κ : Type*} [Nonempty κ] (p : ι → ℝ) (q : κ → ℝ)
    (pair : ∀ a b, p a = q b) (a a' : ι) : p a = p a' := by
  obtain ⟨b⟩ := ‹Nonempty κ›
  exact (pair a b).trans (pair a' b).symm

theorem equal_alphabet {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    {p : ℝ} (hp : 0 < p) (hs : ∑ _i ∈ s, p = 1) (ht : ∑ _i ∈ t, p = 1) :
    s.card = t.card := by
  simp only [Finset.sum_const,nsmul_eq_mul] at hs ht
  have e := mul_right_cancel₀ hp.ne' (hs.trans ht.symm)
  exact_mod_cast e

end IndependentGroups
