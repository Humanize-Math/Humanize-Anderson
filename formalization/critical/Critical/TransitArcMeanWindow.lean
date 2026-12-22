import Critical.TransitArcLegOuterWindow
import Critical.TransitArcLegTiltWindow
import Critical.TransitArcMeanRate
import Critical.TransitArcMeanKernel

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass
set_option maxHeartbeats 230000

variable {ξ δ β B N M A : ℝ}

def MeanWindow (β B ξ δ C α N : ℝ) :=
  OuterWindow β B C α ξ N ∧ MeanAllowance ξ δ N ∧
  ∃ κ > (0:ℝ), StripWindow C α ξ κ N ∧ FlatWindow κ ξ N

theorem mean_windows (hb : 0 < β) (hB : 0 ≤ B)
    (hx : 0 < ξ) (hu : ξ ≤ 1/4) (hd : δ < 1/200) :
    ∃ α₀ > (0:ℝ), ∀ α, 0 < α → α ≤ α₀ → ∀ C, 2 ≤ C →
      ∀ᶠ N in atTop, MeanWindow β B ξ δ C α N := by
  obtain ⟨α₀,hα₀,h⟩ := outer_windows hb hB hx
  refine ⟨α₀,hα₀,?_⟩
  intro α ha hα C hc
  obtain ⟨κ,hk,hw⟩ := strip_windows (show 0 ≤ C by linarith only [hc]) ha hx
  filter_upwards [h α ha hα C hc,mean_allowances hx hu hd,hw,flat_window hk hx]
    with N he hf hg hh
  exact ⟨he,hf,κ,hk,hg,hh⟩

end Critical.LinearFlow.Meter
