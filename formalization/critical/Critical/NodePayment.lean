import Critical.NodeSigned
import Critical.LocalFailures

/-! The per-site error suffices even after summing and rescaling. -/
noncomputable section
namespace Critical.Shield.Parametrization
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 510000

variable {Z S : Type} [MeasurableSpace Z] [MeasurableSpace S]
    {ρ : Measure Z} (p : Parametrization ρ)
local instance latephrateSpace : MeasurableSpace p.X := p.space

theorem paid_node {N K n : ℝ} (hN : 1 ≤ N) (hn : n ≤ 2*N) (hk : K ≤ 6)
    (h : p.affordable N) :
    p.paid 2 (Real.exp (-K*N-5*n)) := by
  obtain ⟨hh,hL,hb⟩ := h
  have he := Real.exp_le_exp.mpr (show -p.L ≤ -100*N by linarith only [hL])
  have hg : 6 ≤ Real.exp (84*N) := by linarith only [hN,Real.add_one_le_exp (84*N)]
  have hp := mul_le_mul_of_nonneg_right hk (zero_le_one.trans hN)
  unfold paid
  calc
    _ ≤ 6*Real.exp (-100*N) := by
      linarith only [hb,he,mul_le_mul_of_nonneg_right hh (Real.exp_pos (-p.L)).le]
    _ ≤ Real.exp (84*N)*Real.exp (-100*N) := mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp]; linarith only [hp,hn]

end Critical.Shield.Parametrization
