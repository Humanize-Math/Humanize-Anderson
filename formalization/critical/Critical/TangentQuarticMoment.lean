import Critical.TangentQuarticConditional
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance slotQuarticMomentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance slotQuarticMomentProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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




open Stay Alarm.OffBall.Source
variable [IsProbabilityMeasure μ] {D c η₀ : ℝ} {y : Contact Z β}

theorem point_charge
    (hg : y.a = matrixHeat G hG)
    (hB : 0 ≤ B) (hV : ∀ z, ‖y.b.V z‖ ≤ B)
    (hw : 0 < w) (hs : y.S = w^2) (hc : 0 ≤ C) (hb : 0 < b) (hd : 0 < d)
    (h₁ : d ≤ D) (hk : ∀ u, KernelCost y.eighth w C b (y.field u))
    (hp : SmallPoints μ y.field y.eighth w M d D (1/b) c)
    (hτ : 0 < τ) (h₂ : (1+C)*d ≤ τ/2)
    (h₃ : 2*Real.exp (-(c*M*d^2))*C^58 ≤ η₀*τ^58)
    (x v : UnitTorus) :
    μ.real {z | τ < w^4*‖y.rawKernel (le_refl (1/4:ℝ)) z (x,v)‖} ≤ η₀ := by
  let E := {z | τ < w^4*‖y.rawKernel (le_refl (1/4:ℝ)) z (x,v)‖}
  have he : MeasurableSet E := measurableSet_lt measurable_const
    (measurable_const.mul (y.raw_measurable (le_refl (1/4:ℝ)) (x,v)).norm)
  have he' : 0 ≤ μ.real E := measureReal_nonneg
  have hh := restricted_raw hg hB hV (by positivity :
      0 ≤ μ.real E*((1+C)*d)^58 + Real.exp (-(c*M*d^2))*C^58)
    he hw hs (fun x v => restricted_moment hw hc hb hd h₁ y.field_meas hk hp x v E he) x v
  have hh' : μ.real E*τ^58 ≤ μ.real E*((1+C)*d)^58 + Real.exp (-(c*M*d^2))*C^58 := by
    refine le_trans ?_ hh
    have hu := y.raw_integrable_power hB hV (⟨μ,inferInstance⟩ : ProbabilityMeasure Z) x v
    have hi : Integrable (fun z => (w^4*‖y.rawKernel (le_refl (1/4:ℝ)) z (x,v)‖)^58) μ := by
      simp_rw [mul_pow (w^4)]
      exact hu.const_mul _
    rw [← smul_eq_mul,← setIntegral_const]
    refine setIntegral_mono_on (integrable_const _) hi.integrableOn he (fun z hz => ?_)
    exact pow_le_pow_left₀ hτ.le (le_of_lt hz) _
  have hx : 2*((1+C)*d)^58 ≤ τ^58 := by
    calc
      _ ≤ 2*(τ/2)^58 := by gcongr
      _ ≤ τ^58 := by rw [div_pow]; linarith only [pow_nonneg hτ.le 58]
  refine le_of_mul_le_mul_right ?_ (pow_pos hτ 58)
  change μ.real E * _ ≤ _
  linarith only [hh',mul_le_mul_of_nonneg_left hx he',h₃]


end Critical.Shield.Spatial.Quartic
