import PaperAlignment.SecantCycle

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantWindowRatesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
open Trajectory (RightSlope)
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {Q X σ : ℝ} {e : State}
local notation "line₀" => secantPath p z c k i
local notation "pt₀" => secantInput L (line₀) r

/-- Analytic constants for the full initial block and the terminal face. -/
structure WalkWindow (v : Gauge W φ m B L) (J K C : ℝ) (hb : β ≤ 1/100000000) : Prop where
  large : v.Large (Real.exp (2*L)) L
  tiny : radiusTime (-β*L) ≤ β
  smooth : 1600*C ≤ Real.exp (5*L)
  length : 5000 ≤ L
  start : FirstStationary W φ m B (J/2) L K hb
  time : 1 + Real.log (8*(2+1+B+1))/2 ≤ β*L/20

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem walk_windows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hb : β ≤ 1/100000000) :
    ∃ K ≥ (1:ℝ), ∀ C : ℝ, ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L), N ≤ L →
      v.WalkWindow J K C hb := by
  obtain ⟨K,hK,hstart⟩ := first_stationary W φ m B (J/2) hb
  refine ⟨K,hK,fun C => ?_⟩
  have hp := q.beta
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp
    ((large_tests W φ m B hb).and hstart)
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop ((-Real.log β)/β),
    eventually_ge_atTop ((1+Real.log (8*(2+1+B+1))/2)*20/β),
    eventually_ge_atTop (5000:ℝ),eventually_ge_atTop (1600*C)] with N h₁ h₂ h₃ h₄ h₅ L v hl
  obtain ⟨hx,hy⟩ := h₀ L (h₁.trans hl)
  refine ⟨hx _ ⟨le_rfl,by linarith only [v.pos]⟩ v,?_,?_,h₄.trans hl,hy,?_⟩
  · rw [radiusTime,← Real.exp_nat_mul]
    refine le_trans ?_ (Real.exp_log hp).le
    apply Real.exp_le_exp.mpr
    push_cast
    linarith only [(div_le_iff₀ hp).mp (h₂.trans hl),Real.log_nonpos hp.le
      (by linarith only [hb] : β ≤ 1)]
  · linarith only [h₅,hl,v.pos,Real.add_one_le_exp (5*L)]
  linarith only [(div_le_iff₀ hp).mp (h₃.trans hl)]


end Gauge
end Critical.Shield.Method.Vary
