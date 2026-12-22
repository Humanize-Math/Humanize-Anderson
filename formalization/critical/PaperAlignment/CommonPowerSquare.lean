import PaperAlignment.CommonPowerPrefix

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonPowerSquareTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance commonPowerSquareTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)



def squareHeat {s : ℝ} (hs : 0 < s) (V : UnitTorusOperator) :=
  ∫ u, ‖physicalHeatSmoothedKernel hs V u‖^2 ∂ρ

theorem weighted_integral (hw : 0 < w) (h : Arc.Convolution w C) (A : ℝ) :
    Integrable (fun p : Pair => (Arc.weight w p.1 p.2*A)^2) ρ ∧
    (∫ p : Pair, (Arc.weight w p.1 p.2*A)^2 ∂ρ) ≤ C*w^4*A^2 := by
  let f (p : Pair) := (Arc.weight w p.1 p.2*A)^2
  have hc : Continuous f := ((Arc.weight_comp hw continuous_fst continuous_snd).mul
    continuous_const).pow 2
  have hi := hc.integrable_of_hasCompactSupport (μ := ρ) (HasCompactSupport.of_compactSpace _)
  refine ⟨hi,?_⟩
  rw [integral_prod f hi]
  refine (integral_mono hi.integral_prod_left (integrable_const (C*w^4*A^2)) (fun x => ?_)).trans_eq (by simp)
  have he (z : UnitTorus) : f (x,z) = Arc.weight w x z*Arc.weight w z x*A^2 := by
    unfold f Arc.weight
    rw [dist_comm z x,mul_pow,←sq]
  have hx : Arc.weight w x x = 1 := by simp [Arc.weight,physicalNonlinearWeight]
  simp_rw [he]
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right ((h x x).trans_eq (by rw [hx,mul_one])) (sq_nonneg _)

theorem weighted_square {s D : ℝ} {hs : 0 < s} {V : Ξ → UnitTorusOperator}
    (hw : 0 < w) (h : Arc.Convolution w C)
    (hm : ∀ f, Measurable (fun z => V z f)) (he : Arc.Entries μ 2 hs w V D) :
    Integrable (fun z => squareHeat hs (V z)) μ ∧
      (∫ z, squareHeat hs (V z) ∂μ) ≤ C*w^4*(D/w^6)^2 := by
  let F (z : Ξ) (u : Pair) := physicalHeatSmoothedKernel hs (V z) u
  let G (q : Ξ × Pair) := ‖F q.1 q.2‖^2
  have hm' : Measurable (Function.uncurry (fun u z => F z u)) := by
    refine measurable_uncurry_of_continuous_of_measurable (u := fun u z => F z u)
      (fun z => continuous_physicalHeatSmoothedKernel _ _) (fun u => ?_)
    exact (innerSL ℂ (physicalHeatVector hs u.1)).measurable.comp (hm _)
  have ha : AEStronglyMeasurable G (μ.prod ρ) :=
    ((hm'.comp measurable_swap).norm.pow_const 2).aestronglyMeasurable
  have hh (u : Pair) : Integrable (fun z => G (z,u)) μ ∧
      (∫ z, G (z,u) ∂μ) ≤ (Arc.weight w u.1 u.2*(D/w^6))^2 := by
    simpa only [Arc.Moment,abs_of_nonneg (norm_nonneg _)] using he u.1 u.2
  obtain ⟨hi,hj⟩ := weighted_integral hw h (D/w^6)
  have hg : Integrable G (μ.prod ρ) := by
    refine (integrable_prod_iff' ha).mpr ⟨.of_forall fun u => (hh u).1,?_⟩
    refine hi.mono' ha.norm.prod_swap.integral_prod_right' ?_
    filter_upwards with u
    simp only [G,Real.norm_of_nonneg (sq_nonneg _)]
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
    exact (hh u).2
  refine ⟨hg.integral_prod_left,?_⟩
  change (∫ z, (∫ u, G (z,u) ∂ρ) ∂μ) ≤ _
  rw [←integral_prod _ hg,integral_prod_symm _ hg]
  exact (integral_mono hg.integral_prod_right hi (fun u => (hh u).2)).trans hj

end Comparison
end Critical.Shield.Reset
