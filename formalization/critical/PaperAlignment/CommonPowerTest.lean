import PaperAlignment.CommonPowerPrefix

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonPowerTestTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance commonPowerTestTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)



local notation "Vec" => (UnitTorus → UnitTorusL2)

def trialSq (f : Vec) (z : UnitTorusL2) := ∫ x, ‖⟪f x,z⟫_ℂ‖^2

theorem trial_eq (f : Vec) (z u : UnitTorusL2)
    (h : (fun x => ⟪f x,z⟫_ℂ) =ᵐ[(volume : Measure UnitTorus)] ⇑u) :
    trialSq f z = ‖u‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner u u)]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  change ⟪f x,z⟫_ℂ = u x at hx
  rw [hx,← norm_sq_eq_re_inner (𝕜 := ℂ)]

variable {s : ℝ} {hs : 0 < s}

theorem trial_heat (hs : 0 < s) (z : UnitTorusL2) :
    trialSq (physicalHeatVector hs) z = ‖torusFourierHeat s hs.le z‖^2 :=
  trial_eq _ _ _ (physicalHeat_apply_eventuallyEq_inner hs z).symm

structure ProbeBound (f : Vec) (hs : 0 < s) (C : ℝ) : Prop where
  cont : Continuous f
  price : ∀ z, trialSq f z ≤ C^2 * trialSq (physicalHeatVector hs) z

variable {f g : Vec}

def trialKernel (f g : Vec) (V : UnitTorusOperator) (p : Pair) :=
  ⟪f p.1,V (g p.2)⟫_ℂ

theorem trial_integrable (hf : Continuous f) (hg : Continuous g) (V : UnitTorusOperator) :
    Integrable (fun p => ‖trialKernel f g V p‖^2) ρ := by
  have hc : Continuous (trialKernel f g V) :=
    (hf.comp continuous_fst).inner (V.continuous.comp (hg.comp continuous_snd))
  exact (hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem bound_left (hf : ProbeBound f hs C) (hg : Continuous g) (V : UnitTorusOperator) :
    (∫ p, ‖trialKernel f g V p‖^2 ∂ρ) ≤
      C^2*(∫ p, ‖trialKernel (physicalHeatVector hs) g V p‖^2 ∂ρ) := by
  have hi := trial_integrable hf.cont hg V
  have hj := trial_integrable (continuous_physicalHeatVector hs) hg V
  rw [integral_prod_symm _ hi,integral_prod_symm _ hj,←integral_const_mul]
  exact integral_mono hi.integral_prod_right (hj.integral_prod_right.const_mul _)
    (fun p => hf.price (V (g p)))

theorem bound_right (hf : Continuous f) (hg : ProbeBound g hs C) (V : UnitTorusOperator) :
    (∫ p, ‖trialKernel f g V p‖^2 ∂ρ) ≤
      C^2*(∫ p, ‖trialKernel f (physicalHeatVector hs) V p‖^2 ∂ρ) := by
  have hi := trial_integrable hf hg.cont V
  have hj := trial_integrable hf (continuous_physicalHeatVector hs) V
  rw [integral_prod _ hi,integral_prod _ hj,←integral_const_mul]
  refine integral_mono hi.integral_prod_left (hj.integral_prod_left.const_mul _) (fun x => ?_)
  have he (f g : Vec) (y : UnitTorus) :
      ‖trialKernel f g V (x,y)‖ = ‖⟪g y,ContinuousLinearMap.adjoint V (f x)⟫_ℂ‖ := by
    rw [trialKernel,←ContinuousLinearMap.adjoint_inner_left,norm_inner_symm]
  simp_rw [he]
  exact hg.price _

end Comparison
end Critical.Shield.Reset
