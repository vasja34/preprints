import Joint.Peeling

namespace Joint

/-- sec:target|Cyclic shift of the three base-four digits -/
def rotate (i x : ℕ) :=
  if i % 3 = 0 then x else if i % 3 = 1 then 4*(x%16) + x/16 else 16*(x%4) + x/4

/-- sec:target|The table is packed in base 32 with address zero at the low end -/
def ask (book i x : ℕ) := book / (32 ^ rotate i x) % 32

/-- sec:target|A joint lookup keeps both replies on the same input -/
def link (book i x : ℕ) := 32 * ask book i x + ask book (i+1) x

/-- sec:target|Packing preserves both marks -/
theorem unpack (book i x : ℕ) :
    link book i x / 32 = ask book i x ∧ link book i x % 32 = ask book (i+1) x := by
  unfold link
  have b : ask book (i+1) x < 32 := Nat.mod_lt _ (by decide)
  omega

/-- sec:structure|Asking from a new start is the same as pushing every input forward -/
theorem phase (book i k x : ℕ) (hx : x < 64) :
    ask book i (rotate k x) = ask book (i+k) x := by
  have h : rotate i (rotate k x) = rotate (i+k) x := by
    unfold rotate
    split_ifs <;> omega
  unfold ask
  rw [h]

/-- sec:structure|Both components change together under a population shift -/
theorem pair_phase (book i k x : ℕ) (hx : x < 64) :
    link book i (rotate k x) = link book (i+k) x := by
  unfold link
  rw [phase book i k x hx, phase book (i+1) k x hx, Nat.add_right_comm i 1 k]

/-- sec:target|All three labelled single histograms -/
def EqualSingles (b : ℕ) (p q : List ℕ) : Prop :=
  ∀ i : ℕ, hist (ask b i) p = hist (ask b i) q

/-- sec:target|A fixed set of additional paired observations -/
def Tie (b : ℕ) (s : List ℕ) (p q : List ℕ) : Prop :=
  EqualSingles b p q ∧ ∀ i ∈ s, hist (link b i) p = hist (link b i) q

/-- sec:target|Uniform recovery for any two permitted populations -/
def Ident (b : ℕ) (s : List ℕ) : Prop :=
  ∀ p q, Lives p → Lives q → Tie b s p q → p.Perm q

/-- sec:target|The three single histograms repeat with period three -/
theorem repeat_ask (b i : ℕ) : ask b i = ask b (i%3) := by
  funext x
  simp [ask, rotate]

/-- sec:target|There are just three ways of keeping an ordered pair -/
theorem repeat_pair (b i : ℕ) : link b i = link b (i%3) := by
  funext x
  have c : (i+1) % 3 = (i%3 + 1) % 3 := by omega
  simp only [link, ask, rotate, Nat.mod_mod, ← c]

/-- sec:proof|One retained pair and its complementary single suffice on a checked order -/
theorem one (b i : ℕ) (d : List ℕ) (h : Cert (link b i) (ask b (i+2)) d) :
    Ident b [i] := by
  intro p q hp hq e
  exact separate h hp hq (e.2 i (by simp)) (e.1 _)

/-- sec:proof|Any design containing the checked consecutive pairs suffices -/
theorem two (b i : ℕ) (d s : List ℕ) (h : Cert (link b i) (link b (i+1)) d)
    (hi : i ∈ s) (hj : (i+1)%3 ∈ s) : Ident b s := by
  intro p q hp hq e
  apply separate h hp hq (e.2 i hi)
  rw [repeat_pair b (i+1)]
  exact e.2 _ hj

/-- sec:proof|A finite obstruction uses projected lists with all multiplicities -/
def conflict (b : ℕ) (s p q : List ℕ) :=
  p.all (· < 64) && q.all (· < 64) && !decide (p.Perm q) &&
  [0,1,2].all (fun i => decide ((p.map (ask b i)).Perm (q.map (ask b i)))) &&
  s.all (fun i => decide ((p.map (link b i)).Perm (q.map (link b i))))

/-- sec:proof|Translating an explicit exchange into failure of uniform identification -/
theorem obstruction (b : ℕ) (s p q : List ℕ) (h : conflict b s p q) : ¬Ident b s := by
  simp only [conflict, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  intro ok
  obtain ⟨⟨⟨⟨hp,hq⟩,ne⟩,a⟩,c⟩ := h
  apply ne
  apply ok p q hp hq
  constructor
  · intro i
    rw [repeat_ask b i]
    have t : i%3 ∈ [0,1,2] := by simp; omega
    exact funext (a _ t).count_eq
  · intro i hi
    exact funext (c i hi).count_eq

end Joint
