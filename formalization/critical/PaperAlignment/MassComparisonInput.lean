import PaperAlignment.SecantStripEndpoints
import PaperAlignment.MassInput

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance massComparisonInputFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open Reset

variable {q' : Plan β} {m' : Method q'.setup} {v' : Gauge W φ m' B L}
variable [StandardBorelSpace Ω] [Nonempty Ω]

def InputComparison (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (m' : Method q'.setup) (B δ ε : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∃ D > (0:ℝ),
    ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L) (v' : Gauge W φ m' B L), N ≤ L → L ≤ 2*N →
      ∀ n : ℕ, L ∈ Icc (n:ℝ) (n+1) →
      ∀ b p z : State, MassInput β L p → MassInput β L z →
      Through (v.sample p) P (-β*N) R → Through (v'.sample z) P (-β*N) R →
      ‖kinetic b-kinetic p‖ ≤ (n:ℝ)^(-ε) → ‖kinetic b-kinetic z‖ ≤ (n:ℝ)^(-ε) →
      ‖(entries (v'.frozenMatrix N (facePoint L z) b) - entries (v.frozenMatrix N (facePoint L p) b)) -
        (kinetic z-kinetic p)‖ +
      N⁻¹*|(v'.frozenClock N (facePoint L z) b-v.frozenClock N (facePoint L p) b)-(clock z-clock p)| ≤
        D*N^(-δ)*(‖kinetic z-kinetic p‖ + N⁻¹*|clock z-clock p|) + Real.exp (-(1/800)*N)

theorem StripComparison.input (h : StripComparison W φ m m' B δ ε) (hb : β ≤ 1) :
    InputComparison W φ m m' B δ ε := by
  filter_upwards [h] with R hj
  obtain ⟨J,⟨D,hD,hd⟩,hJ⟩ := (hj.and (eventually_gt_atTop (massPrice φ B R))).exists
  refine ⟨D,hD,?_⟩
  have he := Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3)))
  filter_upwards [hd,he,eventually_ge_atTop (65536:ℝ)]
    with N hn hl hh L v v' h₀ h₁ n ht b p z hp hz hc hc' hk hk'
  have he' := hl.trans_le (Real.exp_le_exp.mpr h₀)
  exact hn v v' h₀ h₁ n ht b p z ⟨hp.safe hb (hh.trans h₀) he' hJ h₀ hc,hc,hk⟩
    ⟨hz.safe hb (hh.trans h₀) he' hJ h₀ hc',hc',hk'⟩

end Gauge
end Critical.Shield.Method.Vary
