import Critical.TransitArcClockStart
import Critical.TransitArcClockTable

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcClockWindowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth


structure ClockWindow (β D K δ ξ M₀ N : ℝ) : Prop where
  wire : Meter.Trace.wireCost none*(net β M₀/N) ≤ (β/8)/(2*Real.pi^2)
  small : N^(-δ) ≤ β/1000
  fees : K*N^(-δ) ≤ β/1000
  cost : ∀ a : Coordinates.Kinetic, ‖a‖ ≤ net β M₀/N → Meter.firstCost D N ξ a ≤ 1/2 ∧
    ‖a‖ + N^(-δ) + Meter.firstCost D N ξ a ≤ Meter.radius

theorem clock_windows (hb : 0 < β) (hd : 0 < δ) (hξ : ξ < 1)
    (hD : 0 < D₀) (K M₀ : ℝ) :
    ∀ᶠ N in atTop, ClockWindow β D₀ K δ ξ M₀ N := by
  have he := tendsto_rpow_neg_atTop hd
  have hv : Tendsto (fun n : ℝ => net β M₀/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hf : Tendsto (fun n : ℝ => D₀*n^ξ*(net β M₀/n)) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℝ => D₀*net β M₀*n^(-(1-ξ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hξ)).const_mul (D₀*net β M₀)
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
    rw [neg_sub,Real.rpow_sub hn,Real.rpow_one]
    ring
  have hw : Tendsto (fun n : ℝ => Meter.Trace.wireCost none*(net β M₀/n)) atTop (𝓝 0) := by
    simpa using hv.const_mul (Meter.Trace.wireCost none)
  have hk : Tendsto (fun n : ℝ => K*n^(-δ)) atTop (𝓝 0) := by simpa using he.const_mul K
  have hu : Tendsto (fun n : ℝ => net β M₀/n + n^(-δ) + D₀*n^ξ*(net β M₀/n)) atTop (𝓝 0) := by
    simpa using (hv.add he).add hf
  have hp : 0 < β/1000 := by positivity
  filter_upwards [hw.eventually (ge_mem_nhds (show 0 < (β/8)/(2*Real.pi^2) by positivity)),
    he.eventually (ge_mem_nhds hp), hk.eventually (ge_mem_nhds hp),
    hf.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    hu.eventually (ge_mem_nhds Meter.radius_pos),eventually_gt_atTop (0:ℝ)]
    with N h₁ h₂ h₃ h₄ h₅ hn
  refine ⟨h₁,h₂,h₃,?_⟩
  intro a ha
  have h₀ := mul_le_mul_of_nonneg_left ha (show 0 ≤ D₀*N^ξ by positivity)
  exact ⟨h₀.trans h₄,(add_le_add (add_le_add_right ha _) h₀).trans h₅⟩

theorem clock_ranges (hb : 0 < β) (hd : 0 < δ) (hξ : ξ < 1)
    (hD : 0 < D₀) (K M₀ B : ℝ) :
    ∀ᶠ j in atTop, RootWindow β M₀ (scale j) ∧
      1+Real.log (8*(2+1+B+1))/2 ≤ β*scale j/4 ∧
      ∀ N : ℝ, scale j ≤ 2*N → ClockWindow β D₀ K δ ξ M₀ N := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (clock_windows hb hd hξ hD K M₀)
  filter_upwards [scale_tendsto.eventually (root_windows hb M₀),
    scale_tendsto.eventually (eventually_ge_atTop (2*n)),
    scale_tendsto.eventually (eventually_ge_atTop ((1+Real.log (8*(2+1+B+1))/2)*4/β))]
    with j h₁ h₂ h₃
  exact ⟨h₁,by linarith only [(div_le_iff₀ hb).mp h₃],fun N hu => hn N (by linarith only [h₂,hu])⟩

end Gauge
end Critical.Shield.Method.Vary
