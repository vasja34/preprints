import Joint.Queries

namespace Joint

/-- sec:structure|Histogram equality is preserved by any relabelling -/
theorem project {f : ℕ → ℕ} {p q : List ℕ} (h : hist f p = hist f q) (j : ℕ → ℕ) :
    hist (j ∘ f) p = hist (j ∘ f) q := by
  have r : (p.map f).Perm (q.map f) := List.perm_iff_count.mpr (congrFun h)
  have e := r.map j
  rw [List.map_map, List.map_map] at e
  exact funext e.count_eq

/-- sec:structure|A retained pair also determines the two singles -/
theorem projections (b i : ℕ) (p q : List ℕ) (h : hist (link b i) p = hist (link b i) q) :
    hist (ask b i) p = hist (ask b i) q ∧ hist (ask b (i+1)) p = hist (ask b (i+1)) q := by
  have hf : (fun x => x / 32) ∘ link b i = ask b i := funext fun x => (unpack b i x).1
  have hg : (fun x => x % 32) ∘ link b i = ask b (i+1) := funext fun x => (unpack b i x).2
  rw [← hf, ← hg]
  exact ⟨project h _, project h _⟩

/-- sec:structure|Applying one common turn to every copy -/
def turn (k : ℕ) (p : List ℕ) := p.map (rotate k)

/-- sec:structure|The single histograms after a change of start -/
theorem single_turn (b i k : ℕ) (p : List ℕ) (hp : Lives p) :
    hist (ask b i) (turn k p) = hist (ask b (i+k)) p := by
  have e : (turn k p).map (ask b i) = p.map (ask b (i+k)) := by
    rw [turn, List.map_map]
    exact List.map_congr_left fun x hx => phase b i k x (hp _ hx)
  funext a
  simp [hist,e]

/-- sec:structure|The paired histograms after a change of start -/
theorem joint_turn (b i k : ℕ) (p : List ℕ) (hp : Lives p) :
    hist (link b i) (turn k p) = hist (link b (i+k)) p := by
  have e : (turn k p).map (link b i) = p.map (link b (i+k)) := by
    rw [turn, List.map_map]
    exact List.map_congr_left fun x hx => pair_phase b i k x (hp _ hx)
  funext a
  simp [hist,e]

/-- thm:turn|No common turn can refine an equality of all single histograms -/
theorem persistent (b : ℕ) (p q : List ℕ) (hp : Lives p) (hq : Lives q)
    (h : EqualSingles b p q) (k : ℕ) : EqualSingles b (turn k p) (turn k q) := by
  intro i
  rw [single_turn _ _ _ _ hp, single_turn _ _ _ _ hq, h]

/-- thm:turn|One pair at two successive starts resolves the original population -/
theorem together (b i : ℕ) (p q : List ℕ) (hp : Lives p) (hq : Lives q)
    (ok : Ident b [i,(i+1)%3]) (h : Tie b [i] p q) (k : Tie b [i] (turn 1 p) (turn 1 q)) :
    p.Perm q := by
  apply ok p q hp hq
  refine ⟨h.1, ?_⟩
  intro j hj
  rcases List.mem_cons.mp hj with hj|hj
  · exact h.2 j (by simp [hj])
  · have t := k.2 i (by simp)
    rw [joint_turn _ _ _ _ hp, joint_turn _ _ _ _ hq, repeat_pair b (i+1)] at t
    simpa only [List.mem_singleton.mp hj] using t

/-- thm:price|Adding panels cannot destroy identifiability -/
theorem retain (b : ℕ) (s t : List ℕ) (hs : ∀ i ∈ s, i ∈ t) (ok : Ident b s) :
    Ident b t := by
  intro p q hp hq h
  exact ok p q hp hq ⟨h.1, fun i hi => h.2 i (hs i hi)⟩

/-- thm:price|A successful pair design for populations separates individual triplets -/
theorem individual (b : ℕ) (s : List ℕ) (ok : Ident b s)
    (x y : ℕ) (hx : x < 64) (hy : y < 64) (e : ∀ i, ask b i x = ask b i y) : x = y := by
  have h : Tie b s [x] [y] := by
    constructor
    · intro i
      funext a
      simp [hist,e]
    · intro i _
      funext a
      simp [hist,link,e]
  have m := ok [x] [y] (by simpa [Lives]) (by simpa [Lives]) h
  simpa using m

end Joint
