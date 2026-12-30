import Joint.Shift

namespace Joint

/-- sec:example|Base-32 digits of the standard printed function -/
def standard : ℕ := 482319521786428935302686792533004668176023974299452023262315716854385869410445587243759291478214

/-- sec:object|The replies at the three starts in order -/
def history (b x : ℕ) := [ask b 0 x, ask b 1 x, ask b 2 x]

/-- sec:object|TTA and CTA stay together for two readings and split at the third -/
theorem synonyms : history standard 2 = [12,25,9] ∧ history standard 18 = [12,25,20] :=
  by decide +kernel

/-- sec:example|All answer triples used by the six positive addresses -/
theorem six : [2,3,18,19,31,47].map (history standard) =
    [[12,25,9],[12,3,22],[12,25,20],[12,3,1],[18,7,1],[18,7,5]] := by decide +kernel

/-- sec:example|The only possible inputs at the three observed pair labels -/
theorem support :
    ((List.range 64).filter fun x => [409,387,583].contains (link standard 0 x)) =
      [2,3,18,19,31,47] := by decide +kernel

/-- sec:example|Shared marginal fixes both unresolved contributions -/
theorem shared (i v t a r e : ℕ) (hy : i+t=3) (hc : v+a=3) (hg : r+e=2)
    (hi : i=1) (_ht : t=2) (hv : v=2) (ha : a+r=2) (_he : e=1) :
    (i,v,t,a,r,e) = (1,2,2,1,1,1) := by
  simp only [Prod.mk.injEq]
  omega

/-- sec:example|Changing the third-reply totals exchanges the two LY weights -/
theorem changed (i v t a r e : ℕ) (hy : i+t=3) (hc : v+a=3) (hg : r+e=2)
    (hi : i=2) (_ht : t=1) (hv : v=2) (ha : a+r=2) (_he : e=1) :
    (i,v,t,a,r,e) = (2,2,1,1,1,1) := by
  simp only [Prod.mk.injEq]
  omega

/-- sec:example|Equal grand totals do not make four copies fit in a group of three -/
theorem impossible (i t : ℕ) (hy : i+t=3) (hi : i=2) (ht : t=2) : False := by omega

/-- sec:object|Changing the association of bases while keeping the two site counts -/
theorem haplotypes :
    ([(0,1),(2,3)] : List (ℕ × ℕ)).map Prod.fst = [(0,3),(2,1)].map Prod.fst ∧
    ([(0,1),(2,3)] : List (ℕ × ℕ)).map Prod.snd =
      ([(0,3),(2,1)] : List (ℕ × ℕ)).reverse.map Prod.snd ∧
    (0,1) ∉ ([(0,3),(2,1)] : List (ℕ × ℕ)) := by decide +kernel

/-- thm:turn|Each of the two four-copy populations is stationary -/
theorem stationary :
    (turn 1 [0,5,17,20]).Perm [0,5,17,20] ∧ (turn 1 [1,4,16,21]).Perm [1,4,16,21] :=
  by decide +kernel

end Joint
