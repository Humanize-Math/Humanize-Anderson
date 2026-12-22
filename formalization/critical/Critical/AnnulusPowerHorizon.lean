import Critical.AnnulusPowerThreshold

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance moderatePriceHorizonFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance moderatePriceHorizonProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}
open Reset Method.MeanPath Deep

theorem price_end16 {χ ρ : ℝ} (hχ : 0 < χ) (hρ : 0 < ρ) (hr : ρ ≤ χ/(24*10^64)) :
    ∀ᶠ M : ℝ in atTop, ∀ {D t : ℝ} {n : ℕ},
      0 ≤ D → D ≤ M^(χ/4) → (n:ℝ) ≤ 3*M →
      6 * Bounds16.initial16 D (Real.exp t) * Real.exp ((2*10^64)*n*(ρ*(Real.log M/M))) ≤
        M^χ*(Real.exp t)^4 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0 < χ/2 by positivity)).eventually
      (eventually_ge_atTop (12/start16^8))] with M hm hk
  have hp := zero_lt_one.trans_le hm
  have hL := Real.log_nonneg hm
  have hs := start16_pos
  intro D t n hD hD' hn
  have he : Real.exp ((2*10^64)*n*(ρ*(Real.log M/M))) ≤ M^(χ/4) := by
    rw [Real.rpow_def_of_pos hp,Real.exp_le_exp]
    calc
      _ ≤ (2*10^64)*(3*M)*(χ/(24*10^64)*(Real.log M/M)) := by gcongr
      _ = Real.log M*(χ/4) := by field_simp; ring
  calc
    _ ≤ 6 * Bounds16.initial16 D (Real.exp t) * M^(χ/4) := by
      exact mul_le_mul_of_nonneg_left he (by unfold Bounds16.initial16; positivity)
    _ = (12/start16^8)*D*M^(χ/4)*(Real.exp t)^4 := by unfold Bounds16.initial16;ring
    _ ≤ M^(χ/2)*M^(χ/4)*M^(χ/4)*(Real.exp t)^4 := by gcongr
    _ = M^χ*(Real.exp t)^4 := by
      rw [←Real.rpow_add hp,←Real.rpow_add hp,show χ/2+χ/4+χ/4=χ by ring]

end Critical.Shield.Spatial.Quartic
