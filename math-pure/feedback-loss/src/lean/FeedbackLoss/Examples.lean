module

public import FeedbackLoss.Range

@[expose] public section
noncomputable section
namespace FeedbackLoss


namespace Reader

def total : ℝ := ∑ i, count i
def inner : ℝ := core_mass extreme
def increment : ℝ := drift extreme
def endpoint : ℝ := drift extreme / 144
def mixed : ℝ := drift (mix diagonal extreme (3/4)) / 144
def failure : ℝ := drift (mix diagonal reversed (5/6)) / 144

theorem card_total : Reader.total = 48 := by norm_num [total,count,Fin.sum_univ_four]
theorem inner_count : Reader.inner = 24 := by norm_num [inner,core_mass,extreme]
theorem drift_count : Reader.increment = 112 := deck_drift
theorem max_error : Reader.endpoint = 7 / 9 := by norm_num [endpoint,deck_drift]
theorem interior : Reader.mixed = 7 / 12 := by
  unfold mixed
  rw [mix_drift,base_law.2.2,deck_drift]
  norm_num
theorem over_target : Reader.failure = 5 / 6 := by
  unfold failure
  rw [mix_drift,base_law.2.2,reverse_law.2.2]
  norm_num
theorem scalar_pass : ∃ A, calibrated A ∧ FeedbackLoss.drift A / 144 = failure :=
  (scalar_interval failure).mpr (by norm_num [over_target])
theorem marked_fail : ¬ ∃ A, calibrated A ∧ prefixes A ∧ FeedbackLoss.drift A / 144 = failure := by
  rw [marked_interval]
  norm_num [over_target]
theorem edited_table : calibrated (mix diagonal extreme (3/4)) ∧
    prefixes (mix diagonal extreme (3/4)) := by
  exact ⟨mix_law base_law.1 deck_law (by norm_num) (by norm_num),
    mix_prefix base_law.2.1 deck_prefix (by norm_num) (by norm_num)⟩

end Reader
end FeedbackLoss
