import SplitArithmetic.Discovery

/-! A lone negative value forces a type on which every weight vanishes. -/
namespace SplitArithmetic.Discovery
open Finset
variable {ι : Type} {r : ι → ι × ι} {s : Finset ι} {i : ι}

def sunny (r : ι → ι × ι) (s : Finset ι) :=
  ∃ v, balanced r v ∧ (∀ j ∈ s, 0 ≤ v j) ∧ ∃ j ∈ s, 0 < v j

def peaks (r : ι → ι × ι) (s : Finset ι) :=
  ∀ j ∈ s, ∃ v, balanced r v ∧ (∀ k ∈ s, 0 ≤ v k ∧ v k ≤ 1) ∧ v j = 1

theorem daylight (v : s.Nonempty) (p : peaks r s) : sunny r s := by
  obtain ⟨i,u⟩ := v
  obtain ⟨f,a,b,c⟩ := p i u
  exact ⟨f,a,fun j t => (b j t).1,i,u,by rw [c];decide⟩

theorem lone (h : ∀ a, ¬ blank r a) {v} (p : balanced r v)
    (u : v i < 0) : ∃ j, j ≠ i ∧ v j < 0 := by
  have e := p i
  have single (a b : ι) (q : ∀ w, balanced r w → w i = w a + w b) :
      a = i → blank r b := by
    rintro rfl w t
    linarith [q w t]
  have a : (r i).1 ≠ i := fun g => h _ (single _ _ (fun _ t => t i) g)
  have b : (r i).2 ≠ i := fun g => h _ (single _ _ (fun _ t => (t i).trans (add_comm _ _)) g)
  by_cases c : v (r i).1 < 0
  · exact ⟨_,a,c⟩
  exact ⟨_,b,by linarith⟩

variable [DecidableEq ι]

theorem peak_gain (p : peaks r s) (u : i ∈ s) (g : gain r s (r i).1) :
    peaks r (addTwo s (r i).1 (r i).2) := by
  intro k m
  have key (j : ι) (v : j ∈ s) (f : ℚ → ℚ)
      (b : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ f x ∧ f x ≤ x) :
      ∃ w, balanced r w ∧ (∀ t ∈ addTwo s (r i).1 (r i).2, 0 ≤ w t ∧ w t ≤ 1) ∧
      w j = 1 ∧ w (r i).1 = f (w i) := by
    obtain ⟨y,q,l,d⟩ := p j v
    obtain ⟨w,t,z,e⟩ := tune g q (f (y i))
    refine ⟨w,t,?_,(z j v).trans d,by rw [z i u,e]⟩
    intro a ha
    have e₁ := t i
    rw [z i u,e] at e₁
    obtain ⟨l₁,l₂⟩ := l i u
    obtain ⟨b₁,b₂⟩ := b _ l₁ l₂
    simp only [addTwo,mem_insert] at ha
    rcases ha with rfl|rfl|o
    · rw [e]; exact ⟨b₁,b₂.trans l₂⟩
    · constructor <;> linarith
    rw [z _ o];exact l _ o
  simp only [addTwo,mem_insert] at m
  rcases m with rfl|rfl|o
  · obtain ⟨w,t,z,d,e⟩ := key i u id (fun _ a _ => ⟨a,le_rfl⟩)
    exact ⟨w,t,z,e.trans d⟩
  · obtain ⟨w,t,z,d,e⟩ := key i u (fun _ => 0) (fun _ a _ => ⟨le_rfl,a⟩)
    change w (r i).1 = 0 at e
    exact ⟨w,t,z,by linarith [t i]⟩
  obtain ⟨w,t,z,d,_⟩ := key _ o id (fun _ a _ => ⟨a,le_rfl⟩)
  exact ⟨w,t,z,d⟩

theorem sunny_gain (p : sunny r s) (u : i ∈ s) (g : gain r s (r i).1) :
    sunny r (addTwo s (r i).1 (r i).2) := by
  obtain ⟨v,e,n,j,o,d⟩ := p
  obtain ⟨w,t,z,a⟩ := tune g e 0
  refine ⟨w,t,?_,j,by simp [addTwo,o],by rw [z j o];exact d⟩
  intro k m
  simp only [addTwo,mem_insert] at m
  rcases m with rfl|rfl|b
  · exact a.ge
  · linarith [t i,z i u,n i u]
  rw [z _ b];exact n _ b

theorem peak_one (p : peaks r s) (u : i ∈ s)
    (h : (addTwo s (r i).1 (r i).2).card < s.card+2) :
    sunny r (addTwo s (r i).1 (r i).2) := by
  obtain ⟨v,e,n,d⟩ := p i u
  refine ⟨v,e,?_,i,by simp [addTwo,u],by rw [d];decide⟩
  intro j m
  have l := e i
  have b : 0 ≤ v (r i).1 ∧ 0 ≤ v (r i).2 := by
    by_cases a : (r i).1 ∈ s
    · exact ⟨(n _ a).1,by linarith [(n _ a).2]⟩
    by_cases k : (r i).2 ∈ s
    · exact ⟨by linarith [(n _ k).2],(n _ k).1⟩
    by_cases g : (r i).1 = (r i).2
    · rw [g] at l ⊢;constructor <;> linarith
    rw [addTwo,card_insert_of_notMem (by simp [a,g]),card_insert_of_notMem k] at h
    omega
  simp only [addTwo,mem_insert] at m
  rcases m with rfl|rfl|g
  · exact b.1
  · exact b.2
  exact (n _ g).1

variable [Fintype ι]

omit [DecidableEq ι] in
theorem dark (h : reaches r) : ¬ sunny r univ := by
  rintro ⟨v,t,p,i,_,u⟩
  have non (k : ι) := p k (mem_univ k)
  have all (k : ι) : 0 < v k := by
    by_contra! e
    have z : ClosedUnder r (fun j => v j = 0) := by
      intro j a
      constructor <;> linarith [t j,non (r j).1,non (r j).2]
    exact u.ne' (h _ z ⟨k,le_antisymm e (non _)⟩ i)
  obtain ⟨k,_,a⟩ := exists_min_image univ v ⟨i,mem_univ _⟩
  linarith [all k,t k,a (r k).1 (mem_univ _),a (r k).2 (mem_univ _)]

end SplitArithmetic.Discovery
