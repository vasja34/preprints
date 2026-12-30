import Codon.Catalogue
import Codon.Partner

namespace Codon
set_option maxHeartbeats 3000000

/-- sec:question|TGT TGC and GAA GAG give two equalities and one cross-block disagreement -/
theorem opening : digit (book 0) 12 = digit (book 0) 13 ∧
    digit (book 0) 58 = digit (book 0) 59 ∧ digit (book 0) 12 ≠ digit (book 0) 58 :=
  by decide +kernel

/-- sec:question|Each of the four cross pairs differs in all three nucleotide positions -/
theorem distant : ∀ a b : Fin 2,
    let i := 12+a.val
    let j := 58+b.val
    i/16 ≠ j/16 ∧ i/4%4 ≠ j/4%4 ∧ i%4 ≠ j%4 := by decide +kernel

/-- sec:example|The supplied base partner on TCAG -/
def mate (i : Fin 4) : Fin 4 := ⟨(i.val+2)%4,Nat.mod_lt _ (by decide)⟩

/-- sec:example|The supplied partner is its own inverse -/
theorem partner_twice : ∀ i, mate (mate i) = i := by decide +kernel

/-- sec:example|Vary only the third nucleotide in one context -/
def lastSite (i : Fin 25) (slot : ℕ) (b : Fin 4) := digit (book i) (4*slot+b.val)

/-- sec:example|The standard TG context alone distinguishes four partner types -/
theorem one_context : ∀ x y, Both mate (lastSite 0 3) x = Both mate (lastSite 0 3) y → x = y :=
  by decide +kernel

/-- sec:example|In table four every individual context loses a distinction -/
theorem singleton_fails : ∀ k : Fin 16, ∃ x y, x ≠ y ∧
    Both mate (lastSite 3 k.val) x = Both mate (lastSite 3 k.val) y := by decide +kernel

/-- sec:example|In table four TT and AT jointly distinguish the four partner types -/
theorem two_contexts : ∀ x y, Both mate (fun b => (lastSite 3 0 b,lastSite 3 8 b)) x =
    Both mate (fun b => (lastSite 3 0 b,lastSite 3 8 b)) y → x = y := by decide +kernel

/-- sec:example|The alternative TG context in table four keeps T and C together -/
theorem changed : Both mate (lastSite 3 3) 0 = Both mate (lastSite 3 3) 1 := by decide +kernel
end Codon
