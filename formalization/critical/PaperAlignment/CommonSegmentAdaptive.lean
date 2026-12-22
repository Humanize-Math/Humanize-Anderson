import Critical.SpatialRestartOrbitAdaptiveMean
import Critical.TransitArcMeanExpense

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass
open scoped FixedMass NNReal
set_option maxHeartbeats 330000

variable {α β B ξ δ ε : ℝ}

theorem SignalWindow.segment_adaptive (ha : 0 < α) (hx : 0 < ξ) (he : 0 < ε)
    (hu : 512*ε ≤ ξ) : ∀ᶠ N in atTop, SignalWindow β B α ξ δ N →
      SignalWindow β B (α/N^ε) ξ δ N := by
  filter_upwards [adaptive_flat (by positivity : 0 < 64*α) hx he hu,
    eventually_ge_atTop (1:ℝ)] with N h hN h₀
  obtain ⟨D,ρ,γ,K,hb,hg,hn,_,hw,hl,_,hc⟩ := h₀
  have hp := zero_lt_one.trans_le hN
  have h₁ := div_le_self ha.le (Real.one_le_rpow hN he.le)
  refine ⟨D,ρ,γ,K,hb,hg,hn,by positivity,?_,?_,?_,hc⟩
  · exact (mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans hw
  · apply le_trans _ hl
    gcongr
  rw [←mul_div_assoc]
  exact h

#print axioms SignalWindow.segment_adaptive
end Critical.LinearFlow.Meter
