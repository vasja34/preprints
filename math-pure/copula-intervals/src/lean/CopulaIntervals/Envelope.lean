module

public import CopulaIntervals.Rounding

@[expose] public section

namespace Prefix

/-- Both endpoints at every position have individual witnesses. -/
def Coherent (n : ℕ) (a b : Grid ℤ) : Prop :=
  ∀ i j, i ≤ n → j ≤ n →
    (∃ f, RealCopula n f ∧ Within n a b f ∧ f i j = (a i j : ℝ)) ∧
    (∃ f, RealCopula n f ∧ Within n a b f ∧ f i j = (b i j : ℝ))

theorem endpoint_step {n : ℕ} {a b : Grid ℤ} (h : Coherent n a b)
    {i j u v : ℕ} (i₀ : i ≤ n) (j₀ : j ≤ n) (u₀ : u ≤ n) (v₀ : v ≤ n)
    (move : ∀ f, RealCopula n f → f i j ≤ f u v ∧ f u v ≤ f i j+1) :
    Step (a i j) (a u v) ∧ Step (b i j) (b u v) := by
  obtain ⟨⟨f,hf,bf,xf⟩,⟨g,hg,bg,xg⟩⟩ := h i j i₀ j₀
  obtain ⟨⟨p,hp,bp,xp⟩,⟨q,hq,bq,xq⟩⟩ := h u v u₀ v₀
  have low : (a i j : ℝ) ≤ a u v := by
    linarith [(bp i j i₀ j₀).1,(move p hp).1]
  have low' : (a u v : ℝ) ≤ a i j + (1:ℝ) := by
    linarith [(bf u v u₀ v₀).1,(move f hf).2]
  have high : (b i j : ℝ) ≤ b u v := by
    linarith [(bg u v u₀ v₀).2,(move g hg).1]
  have high' : (b u v : ℝ) ≤ b i j + (1:ℝ) := by
    linarith [(bq i j i₀ j₀).2,(move q hq).2]
  exact ⟨⟨by exact_mod_cast low,by exact_mod_cast low'⟩,
    ⟨by exact_mod_cast high,by exact_mod_cast high'⟩⟩

theorem coherent_endpoints {n : ℕ} {a b : Grid ℤ} (h : Coherent n a b)
    (width : ∀ i j, i ≤ n → j ≤ n → b i j ≤ a i j+1) : Endpoints n a b := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have margin (u v : ℕ) (z : ℤ) (p : u ≤ n) (q : v ≤ n)
        (fixed : ∀ f, RealCopula n f → f u v = z) :
        a u v = z ∧ b u v = z := by
      obtain ⟨⟨f,hf,_,e⟩,⟨g,hg,_,d⟩⟩ := h u v p q
      exact ⟨by exact_mod_cast e.symm.trans (fixed f hf),
        by exact_mod_cast d.symm.trans (fixed g hg)⟩
    have x := margin 0 i 0 (by omega) hi (fun f hf => by simpa using (hf.1 i hi).1)
    have y := margin i 0 0 hi (by omega) (fun f hf => by simpa using (hf.1 i hi).2.1)
    have z := margin i n i hi le_rfl (fun f hf => by simpa using (hf.1 i hi).2.2.1)
    have w := margin n i i le_rfl hi (fun f hf => by simpa using (hf.1 i hi).2.2.2)
    exact ⟨x.1,y.1,z.1,w.1,x.2,y.2,z.2,w.2⟩
  · intro i j hi hj
    obtain ⟨f,_,bnd,_⟩ := (h i j hi hj).1
    have x := bnd i j hi hj
    exact ⟨by exact_mod_cast x.1.trans x.2,width i j hi hj⟩
  · intro i j hi hj
    have x := endpoint_step h (Nat.le_of_lt hi) hj hi hj
      (fun f hf => (unit_step hf i j hi hj).1)
    have y := endpoint_step h hj (Nat.le_of_lt hi) hj hi
      (fun f hf => (unit_step hf i j hi hj).2)
    exact ⟨x.1,x.2,y⟩
  · intro i j k l u v x y
    have p := u.trans v
    have q := x.trans y
    have rect (f : Grid ℝ) (hf : RealCopula n f) (w : Within n a b f) :
        (a i l : ℝ)+a j k ≤ b i k+(f j l) ∧
        (a i l : ℝ)+a j k ≤ f i k+(b j l : ℝ) ∧
        f i l+(a j k : ℝ) ≤ b i k+(b j l : ℝ) ∧
        (a i l : ℝ)+f j k ≤ b i k+(b j l : ℝ) := by
      have r := hf.2 i j k l u v x y
      have t := (w i l p y).1
      have g := (w j k v q).1
      have m := (w i k p q).2
      have s := (w j l v y).2
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    obtain ⟨f,hf,wf,ef⟩ := (h j l v y).1
    obtain ⟨g,hg,wg,eg⟩ := (h i k p q).1
    obtain ⟨r,hr,wr,er⟩ := (h i l p y).2
    obtain ⟨s,hs,ws,es⟩ := (h j k v q).2
    have one := (rect f hf wf).1
    have two := (rect g hg wg).2.1
    have three := (rect r hr wr).2.2.1
    have four := (rect s hs ws).2.2.2
    rw [ef] at one
    rw [eg] at two
    rw [er] at three
    rw [es] at four
    exact ⟨by exact_mod_cast one,by exact_mod_cast two,
      by exact_mod_cast three,by exact_mod_cast four⟩

end Prefix
