import PaperAlignment.CommonCovariance

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonCovBallTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Decay Decay.MatrixLine Trajectory.FirstContact.Contact
open Alarm.OffBall.Collar
variable {Ξ : Type} [MeasurableSpace Ξ]

open Stay.Source.EndpointKernel Cluster

local notation "Quad" => (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)
variable {L c w : ℝ} {K₀ : Tape j → Pair → ℂ}

open ProbabilityTheory

open Topology
variable {hσ : 0 < σ} {hu : σ ≤ 1} 

local instance commonCovBallTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)

def quadFee (T U : ℝ) (p : Quad) := if diameter p < T then U else 0

theorem quad_volume {T U : ℝ} (ht : 0 < T) (hu' : 0 ≤ U) :
    Integrable (quadFee T U) ν₄ ∧
    (∫ p, quadFee T U p ∂ν₄) ≤ (2*T)^12*U := by
  let f := quadFee T U
  have hm : Measurable f := by
    have hc : Measurable diameter := by unfold diameter; fun_prop
    exact measurable_const.ite (measurableSet_lt hc measurable_const) measurable_const
  have hi : Integrable f ν₄ := by
    refine .mono' (integrable_const U) hm.aestronglyMeasurable (.of_forall fun p => ?_)
    unfold f quadFee
    split
    · exact (Real.norm_of_nonneg hu').le
    · rw [norm_zero];exact hu'
  refine ⟨hi,?_⟩
  obtain ⟨hi',he⟩ := fee_inside ht (show 0 ≤ (2*T)^8*U by positivity) (le_refl 0)
  rw [integral_prod f hi]
  refine (integral_mono hi.integral_prod_left hi' (fun p => ?_)).trans
    (he.trans_eq (by ring))
  unfold sectionFee
  by_cases hp : dist p.1 p.2 < T
  · rw [if_pos hp]
    let B := Metric.ball p.1 T
    have hb : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hq (q : Pair) : f (p,q) = (B ×ˢ B).indicator (fun _ => U) q := by
      unfold f quadFee diameter B
      simp only [indicator,max_lt_iff,hp,true_and,Set.mem_prod,Metric.mem_ball]
      rw [dist_comm p.1 q.1, dist_comm p.1 q.2]
    simp_rw [hq]
    rw [integral_indicator (hb.prod hb),setIntegral_const,smul_eq_mul,Measure.real,
      Measure.prod_prod,ENNReal.toReal_mul,← Measure.real,← sq]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ measureReal_nonneg
      (ball_upper _ ht) 2).trans_eq (by ring)) hu'
  rw [if_neg hp]
  have hq (q : Pair) : f (p,q) = 0 := by
    refine if_neg ?_
    exact not_lt.mpr ((le_of_not_gt hp).trans (le_max_left _ _))
  simp_rw [hq]
  simp

end Comparison
end Critical.Shield.Reset
