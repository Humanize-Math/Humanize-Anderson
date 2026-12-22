import PaperAlignment.CommonPowerCross

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonPowerThreeTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Alarm.OffBall.Source Alarm.OffBall.Source.Arc
open Alarm.Mass.Force
variable {Ξ : Type} [MeasurableSpace Ξ]

open Stay.Source.EndpointKernel Cluster

local notation "Quad" => (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)
variable {L c w : ℝ} {K₀ : Tape j → Pair → ℂ}

open ProbabilityTheory

open Topology
variable {hσ : 0 < σ} {hu : σ ≤ 1} 

local instance commonPowerThreeTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)



theorem three_complex (a b c : ℂ) :
    ‖a+b+c‖^2 ≤ 3*(‖a‖^2+‖b‖^2+‖c‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) 2).trans ?_
  nlinarith only [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖b‖-‖c‖)]

local notation "Vec" => (UnitTorus → UnitTorusL2)
variable {f g h : Vec} {s : ℝ} {hs : 0 < s}

theorem three_bound (hf : ProbeBound f hs C) (hg : ProbeBound g hs 1)
    (hh : ProbeBound h hs C) (V : UnitTorusOperator) :
    (∫ p, ‖trialKernel f g V p + trialKernel g h V p + trialKernel f h V p‖^2 ∂ρ) ≤
      3*(2*C^2+C^4)*squareHeat hs V := by
  have ha := trial_integrable hf.cont hg.cont V
  have hb := trial_integrable hg.cont hh.cont V
  have hc := trial_integrable hf.cont hh.cont V
  have hi : Integrable (fun p =>
      ‖trialKernel f g V p + trialKernel g h V p + trialKernel f h V p‖^2) ρ := by
    have hu : Continuous (fun p => trialKernel f g V p + trialKernel g h V p +
        trialKernel f h V p) := by
      have := hf.cont
      have := hg.cont
      have := hh.cont
      unfold trialKernel
      fun_prop
    exact (hu.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (integral_mono hi (((ha.add hb).add hc).const_mul (3:ℝ))
    (fun p => three_complex _ _ _)).trans ?_
  erw [integral_const_mul,integral_add (ha.add hb) hc,integral_add ha hb]
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (trial_pair hf hg V)
    (trial_pair hg hh V)) (trial_pair hf hh V)) (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

end Comparison
end Critical.Shield.Reset
