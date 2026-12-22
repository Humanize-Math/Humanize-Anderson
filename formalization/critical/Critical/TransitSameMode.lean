import Critical.FastModes
import Critical.LinearBackwardFast

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSameModeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}



variable {D' ζ V E : ℝ}

namespace Gauge


open Trajectory (Chart)
open Trajectory.Chart Trajectory.Body.Link LinearFlow LinearFlow.GridLine

def FastWindow (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R T : ℝ) : Prop :=
  ∀ᶠ J in atTop, ∃ A A' : ℝ, ∀ D₀ : ℝ, ∀ᶠ j in atTop,
    (∀ s : Gauge W φ m B (scale j), s.Transverse J R A D₀ T) ∧
    (∀ s : Gauge W φ m.half B (scale (j+1)), s.Transverse J R A' D₀ T)

theorem FastWindow.comparisons {R T δ κ ξ : ℝ}
    (ht : FastWindow W φ m B R T)
    (hA : 1 ≤ A) (h₁ : 0 < δ) (hu' : δ < 1)
    (hL : 0 < L) (hξ : 2*ξ+δ < 1/2) (hK : Ample (A/2)) (hP : L ≤ (A/2)/4)
    (D : ℝ) :
    ∀ᶠ j in atTop, ∀ p z : ℕ → Record.Box,
      Ends β D j (p j) (z j) →
      Ends (β/2) D (j+1) (p (j+1)) (z (j+1)) →
      FourModes W φ m B R T p z j A δ κ L ξ →
      Comparison (firstChange j (p j) (z j)) (firstChange (j+1) (p (j+1)) (z (j+1)))
        (secondChange (p j) (z j)) (secondChange (p (j+1)) (z (j+1))) A (scale j) δ κ := by
  obtain ⟨J,M,M',hw⟩ := ht.exists
  obtain ⟨P₀,hM⟩ := LinearFlow.Meter.control_exists hL
  obtain ⟨A₀,hA₀⟩ := LinearFlow.Meter.Trace.nearby
  have h₈ := LinearFlow.Meter.budget P₀ L (zero_lt_one.trans_le hA) hξ
  have hs₀ : Tendsto (fun j => 1/Real.sqrt (scale j)) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_apply,Function.comp_def,Real.sqrt_inv,Real.sqrt_zero] using
      scale_tendsto.inv_tendsto_atTop.sqrt
  have ht := hs₀.eventually (ge_mem_nhds (show 0 < (β/2)/1024 by have := q.beta; positivity))
  have h₉ := fine_large q.beta D (A/2) A₀ h₁ hu'
  have h₁₀ := fine_large (half_pos q.beta) D (A/2) A₀ h₁ hu'
  filter_upwards [ht,hw D,scale_tendsto.eventually h₈,scale_tendsto.eventually h₉,
    scale_tendsto.eventually h₁₀,scale_tendsto.eventually (eventually_ge_atTop (32*D)),
    scale_tendsto.eventually (eventually_ge_atTop (2:ℝ))] with j hβ hreg hvv hrr hss hd hn
  rintro p z he he' ⟨v,v',hs⟩
  have hf := hs.facets (hreg.1 v) (hreg.2 v') he he' hβ hA₀ hrr hss hK h₁.le hP hM hvv
  exact hf.comparison (hreg.1 v) (hreg.2 v') he he' hA hn hd

end Gauge
end Critical.Shield.Method.Vary
