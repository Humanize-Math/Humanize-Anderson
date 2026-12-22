import PaperAlignment.CommonPowerPrefix

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonPowerBallTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance commonPowerBallTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)



def insidePair (g : Pair → ℝ) (T : ℝ) (p : Quad) : ℝ :=
  if dist p.1.1 p.2.1 < T ∧ dist p.1.1 p.2.2 < T then g p.1 else 0

theorem inside_estimate {g : Pair → ℝ} (h : Integrable g ρ)
    (hm : Measurable g) (hg : ∀ x, 0 ≤ g x) {T : ℝ} (ht : 0 < T) :
    Integrable (insidePair g T) ν₄ ∧
    (∫ p, insidePair g T p ∂ν₄) ≤ (2*T)^8*(∫ u, g u ∂ρ) := by
  let f := insidePair g T
  have hd : Measurable f := by
    unfold f insidePair
    apply (hm.comp measurable_fst).ite _ measurable_const
    have ha : Measurable (fun p : Quad => dist p.1.1 p.2.1) := by fun_prop
    have hb : Measurable (fun p : Quad => dist p.1.1 p.2.2) := by fun_prop
    exact (measurableSet_lt ha measurable_const).inter
      (measurableSet_lt hb measurable_const)
  have hu : Integrable (fun p : Quad => g p.1) ν₄ := by
    simpa using h.mul_prod (integrable_const (μ := ρ) (1:ℝ))
  have hi : Integrable f ν₄ := by
    refine hu.mono' hd.aestronglyMeasurable (.of_forall fun p => ?_)
    unfold f insidePair
    split
    · exact (Real.norm_of_nonneg (hg _)).le
    rw [norm_zero]
    exact hg _
  refine ⟨hi,?_⟩
  rw [integral_prod f hi,←integral_const_mul]
  refine integral_mono hi.integral_prod_left (h.const_mul _) (fun x => ?_)
  let B := Metric.ball x.1 T
  have hb : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have he (y : Pair) : f (x,y) = (B ×ˢ B).indicator (fun _ => g x) y := by
    unfold f insidePair B
    simp only [indicator,Set.mem_prod,Metric.mem_ball]
    rw [dist_comm x.1 y.1,dist_comm x.1 y.2]
  simp_rw [he]
  rw [integral_indicator (hb.prod hb),setIntegral_const,smul_eq_mul,Measure.real,
    Measure.prod_prod,ENNReal.toReal_mul,← Measure.real,← sq]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ measureReal_nonneg
    (ball_upper _ ht) 2).trans_eq (by ring)) (hg x)

def insidePrice (g : Pair → ℝ) (T : ℝ) (p : Quad) :=
  insidePair g (2*T) p + insidePair g (2*T) p.swap

theorem inside_price {g : Pair → ℝ} (h : Integrable g ρ)
    (hm : Measurable g) (hg : ∀ x, 0 ≤ g x) {T : ℝ} (ht : 0 < T) :
    Integrable (insidePrice g T) ν₄ ∧
    (∫ p, insidePrice g T p ∂ν₄) ≤ 2*(2*(2*T))^8*(∫ u, g u ∂ρ) := by
  obtain ⟨hi,hj⟩ := inside_estimate h hm hg (show 0 < 2*T by positivity)
  have hs : Integrable (fun p : Quad => insidePair g (2*T) p.swap) ν₄ :=
    hi.swap
  refine ⟨hi.add hs,?_⟩
  unfold insidePrice
  rw [integral_add hi hs,integral_prod_swap]
  exact (add_le_add hj hj).trans_eq (by ring)

end Comparison
end Critical.Shield.Reset
