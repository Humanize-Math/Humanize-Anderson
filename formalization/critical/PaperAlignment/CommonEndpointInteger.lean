import PaperAlignment.CommonEndpointSingle

/-! Specialize N = Z = n. This gives every sufficiently large integer
strip, with the original height n⁻⁷⁰ and terminal log radius −a n. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointIntegerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C α Z η : ℝ} {r : Rules}

open Trajectory (StripPoint fromPaper)
open Trajectory.Rules (PaperField)
open Trajectory (physicalSpeed NearLip)
open Trajectory.Chart (fieldCost moveCost)
open scoped ENNReal

open TwoLoop.Physical
open Trajectory (Sensors)
variable {x₀ : State}

variable {ε θ E : ℝ} {v : PaperField r N n η}
variable {a b : ℝ} {γ : ℝ → StripPoint}


variable [StandardBorelSpace Ω] [Nonempty Ω]

def IntegerDetectorFields (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B α : ℝ) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ J in atTop, ∃ (r : Rules) (C θ K : ℝ), 0 < θ ∧ θ ≤ 1/5000 ∧
    0 ≤ K ∧ Gauge.MeasuredClocks W φ m B J R ∧
    ∀ ε > (0:ℝ), ∀ E : ℝ, ∀ᶠ n : ℕ in atTop,
      DetectorExact W φ m B J R n n ∧
      ∀ f : UnitTorusL2, ‖f‖ ≤ E →
      let u := dampedRules W φ m B J R C r
      let η := 1/Real.sqrt (2*(n:ℝ))
      ∃ v : PaperField u n n η, SingleDetector W φ m B J R n η n u v f ∧
        (∀ p, ‖kinetic (v.velocity p)‖ ≤ (u.K*4^(1+1/200:ℝ))*(n:ℝ)^(-1-1/200:ℝ)) ∧
        DetectorEstimates W φ m B J R α C θ K n n n r v ∧
        ClosedPowerTrack W φ m B J R n η ε n u v

theorem SingleDetectorFields.integers (hd : SingleDetectorFields W φ m B α) :
    IntegerDetectorFields W φ m B α := by
  refine hd.mono fun R hR => hR.mono ?_
  rintro J ⟨r,C,θ,K,ht,ht',hk,hc,h⟩
  refine ⟨r,C,θ,K,ht,ht',hk,hc,?_⟩
  intro ε he E
  have hh : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually (h ε he E)] with n hn
  have hp : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hl : (n:ℝ) < (n:ℝ)+1 := by linarith
  exact hn n ⟨le_rfl,by linarith only [hp]⟩ n ⟨hl.le,by linarith only [hp]⟩ hl

end Critical.Shield.Method.Vary
