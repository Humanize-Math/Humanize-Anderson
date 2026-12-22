import Critical.TangentFlatStart
import Critical.TangentWindTests
import Critical.OriginPointReal

/-! Initial stationary estimates from the actual scalar mode, block norm
and paired Fourier symbol, all at the same first radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatStationaryInit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent.Match Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

def FirstStationary (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J N C : ℝ) (hu : β ≤ 1/100000000) : Prop :=
  ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ),
    w ∈ Plate β J A → 0 < w.2.1.2.1 → w.2.1.2.1^2*N ≤ 64 →
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-A) →
    ∀ e : Bounds, StationaryStart ((s.measurements p hu hw e).m 0)
      (r.firstNorm h σ) (Shot.firstFourth (r.pairedSymbol h hw σ) σ) w.2.1.2.1 C

theorem first_stationary (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∃ C ≥ (1:ℝ), ∀ᶠ N in atTop, FirstStationary W φ m B J N C hu := by
  obtain ⟨K,hK,h⟩ := Shot.first_uniform W φ m B J hu
  let C := max K 1
  have hc : 0 ≤ C := hK.le.trans (le_max_left _ _)
  refine ⟨C,le_max_right _ _,?_⟩
  filter_upwards [h (le_max_left K 1),Shot.fourth_uniform W φ m B J hu hc,
    first_mass W φ m B J hu,eventually_ge_atTop (100:ℝ)] with N hD hF hm hn
  intro A θ s w hw p hp hg hq e₀ r σ j ha hr e
  have hf : (ν₀).real (e₀.safe j)ᶜ ≤ 1/100 := by
    refine hr.trans ?_
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [hn,p.low,Real.add_one_le_exp A])
  obtain ⟨h₁,h₂,h₃⟩ := hm s hw p hp hq ha hf e
  have hd := (hD hw p hp ha).2 0 0
    (by rw [abs_zero]; positivity) (by rw [abs_zero]; positivity)
  obtain ⟨hf₀,hf'⟩ := hF hw p hp ha hr
  obtain ⟨hl,hm,hn,hv⟩ := hf' 0 0
    (by rw [abs_zero]; positivity) (by rw [abs_zero]; positivity)
  exact StationaryStart.of_columns hg hd ⟨hf₀,hl,hm,hn,hv⟩ h₁ h₂ h₃

end Gauge
end Critical.Shield.Method.Vary
