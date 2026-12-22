import Critical.MeterPath
import Critical.MeterTests

/-! A physical criterion for the signed two-sided meter estimate.
An arbitrary exponential second-moment budget suffices, provided
the probability exponent is two units larger. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open RollingNoise.Six

namespace Shot
variable (p : s.Shot y) {v : Input} {Z : (ℕ → Ω) → Scales A} {E : Set (ℕ → Ω)}
    {H Γ I : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
    {U : (ℕ → Ω) → H →L[ℝ] UnitTorusOperator}

private theorem truncation {X Y n : ℝ} (h : X ≤ Real.exp (-(Y+2)*n))
    {D : ℝ} (hd : D ≤ Real.exp (Y*n)) :
    X*Real.exp ((Y+1)*n) + (2*Real.exp (Y*n) + 2*D)/Real.exp ((Y+1)*n) ≤
      5*Real.exp (-n) := by
  refine (add_le_add (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
    (div_le_div_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))) (Real.exp_pos _).le)).trans_eq ?_
  rw [← Real.exp_add,show -(Y+2)*n+(Y+1)*n = -n by ring,
    ← add_mul, mul_div_assoc,← Real.exp_sub,show Y*n-(Y+1)*n = -n by ring]
  ring

theorem physical (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hc : Coupled φ (Seed.copy W 0) Z)
    (b : Motion (ℕ → Ω) Γ I H)
    (hm : MeasurableSet E)
    (hd : ∀ᵐ z ∂(ν₀).restrict E, hw.self_of_nhds.good (s.grid.firstFace y) z)
    (hu : b.Usable ν₀ ρ (p.sample w) (p.gradient w U))
    (hi : Integrable (fun z => (p.gradient w U z (b.average ρ z))^2) ν₀)
    {Y V n : ℝ}
    (hs : SquareSecants ν₀ p.sample w v (Real.exp (Y*n)))
    (hx : (ν₀).real Eᶜ ≤ Real.exp (-(Y+2)*n))
    (hq : (∫ z, (p.gradient w U z (b.average ρ z))^2 ∂ν₀) ≤ Real.exp (Y*n))
    (hf : let D := hw.self_of_nhds.jet v Z (s.grid.firstFace y)
          let d := p.differential w v (fun z => D z + U z (b.average ρ z))
          IntegrableOn (fun z => |d z|) E ν₀ ∧
            (∫ z in E, |d z| ∂ν₀) + 5*Real.exp (-n) ≤ V) :
    p.Balanced w v V :=
  p.balanced_motion b hm (path_differential v hw hc p.bound hd) hu hi hf.1 hs
    (Real.exp_pos ((Y+1)*n)) ((add_le_add le_rfl (truncation hx hq)).trans hf.2)

end Shot
end Gauge
end Critical.Shield.Method.Vary
