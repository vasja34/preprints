import Splitting.Devices

/-! Numbers are selected among devices by closure. The definition contains
neither a named positive generator nor a constructor for a numeral. -/
namespace Splitting
open Term Form Run
abbrev Device := Term → Term

def zeroMap : Device := fun _ => c
def increment (f : Device) : Device := fun x => f x ◇ x

def Closed (p : Device → Prop) : Prop :=
  p zeroMap ∧ (∀ f, p f → p (increment f)) ∧
    ∀ f g, p f → EquivalentMaps f g → p g

def Number (f : Device) : Prop := ∀ p, Closed p → p f

theorem number_closed : Closed Number :=
  ⟨fun _ h => h.1, fun f hf p h => h.2.1 f (hf p h),
    fun f g hf e p h => h.2.2 f g (hf p h) e⟩

theorem number_induction {p : Device → Prop} (z : p zeroMap)
    (step : ∀ f, Number f → p f → p (increment f))
    (same : ∀ f g, Number f → p f → EquivalentMaps f g → p g)
    {f : Device} (hf : Number f) : p f := by
  apply (hf (fun g => Number g ∧ p g) ?_).2
  exact ⟨⟨number_closed.1,z⟩,fun g h => ⟨number_closed.2.1 g h.1,step g h.1 h.2⟩,
    fun g k h e => ⟨number_closed.2.2 g k h.1 e,same g k h.1 h.2 e⟩⟩

theorem map_transfer {f g : Device} (hf : AddMap f) (e : EquivalentMaps f g) : AddMap g :=
  ⟨fun x _ h => (e x).symm.trans ((hf.1 _ _ h).trans (e _)),fun x y =>
    (e _).symm.trans ((hf.2 x y).trans (.pair (e _) (e _)))⟩

theorem number_device {f : Device} (h : Number f) : AddMap f :=
  h AddMap ⟨lawful c,fun _ hg => (device_closure hg (lawful a)).1,
    fun _ _ hg e => map_transfer hg e⟩

def Forward (s : Form) := s = mid ∨ ∃ r, s = pos r

theorem code_shape {f : Device} (h : Number f) : Forward (normal (f a)) := by
  refine h (fun g => Forward (normal (g a))) ⟨.inl rfl,?_,?_⟩
  · intro g hg
    change Forward (up (normal (g a)))
    rcases hg with e|⟨r,e⟩
    · rw [e]; exact .inr ⟨tip,rfl⟩
    · rw [e]; exact .inr ⟨more r,rfl⟩
  · intro g k hg e
    change Forward (normal (k a))
    rw [← (normal_iff _ _).mp (e a)]
    exact hg

theorem number_run (r : Run) : Number (act (runOf a r)) := by
  induction r with
  | tip =>
    exact number_closed.2.2 _ _ (number_closed.2.1 _ number_closed.1)
      (fun x => first_neutral x)
  | more r ih => exact number_closed.2.1 _ ih

theorem number_iff (f : Device) :
    Number f ↔ AddMap f ∧ Forward (normal (f a)) := by
  refine ⟨fun h => ⟨number_device h,code_shape h⟩,?_⟩
  rintro ⟨hf,h⟩
  have hn : Number (act (showForm (normal (f a)))) := by
    rcases h with e|⟨r,e⟩
    · rw [e]; exact number_closed.1
    · rw [e]; exact number_run r
  exact number_closed.2.2 _ _ hn (fun x => ((represent hf x).trans
    (change_code (reduces _) x)).symm)

theorem successor_injective (f g : Device) :
    EquivalentMaps (increment f) (increment g) ↔ EquivalentMaps f g :=
  ⟨fun h x => cancel (h x), fun h x => .pair (h x) (.refl _)⟩

theorem successor_nonzero {f : Device} (h : Number f) :
    ¬ EquivalentMaps (increment f) zeroMap := by
  intro e
  have he : up (normal (f a)) = mid := (normal_iff _ _).mp (e a)
  rcases code_shape h with w|⟨r,w⟩ <;> rw [w] at he <;> contradiction

theorem count_add {f g : Device} (hf : Number f) (hg : Number g) :
    Number (adjoinMaps f g) := by
  refine hg (fun k => Number (adjoinMaps f k)) ⟨?_,?_,?_⟩
  · exact number_closed.2.2 _ _ hf (fun _ => (neutral _).symm)
  · exact fun _ h => number_closed.2.2 _ _ (number_closed.2.1 _ h)
      (fun _ => .assoc _ _ _)
  · exact fun _ _ h e => number_closed.2.2 _ _ h (fun x => .pair (.refl _) (e x))

theorem count_mul {f g : Device} (hf : Number f) (hg : Number g) :
    Number (f ∘ g) :=
  hf (fun k => Number (k ∘ g)) ⟨number_closed.1,fun _ h => count_add h hg,
    fun _ _ h e => number_closed.2.2 _ _ h (fun x => e (g x))⟩

theorem recursive_laws (f g : Device) :
    EquivalentMaps (adjoinMaps f zeroMap) f ∧
    EquivalentMaps (adjoinMaps f (increment g)) (increment (adjoinMaps f g)) ∧
    EquivalentMaps (zeroMap ∘ g) zeroMap ∧
    EquivalentMaps (increment f ∘ g) (adjoinMaps (f ∘ g) g) :=
  ⟨fun _ => neutral _,fun _ => (Eqv.assoc _ _ _).symm,fun _ => .refl _,fun _ => .refl _⟩

end Splitting
