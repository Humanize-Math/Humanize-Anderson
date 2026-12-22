import PaperAlignment.CommonPowerCost
import PaperAlignment.CommonPowerVariance

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonPowerPairsTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance commonPowerPairsTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)



variable {G : KineticMatrix} {ε : ℝ}

theorem mean_of_pair {f : Ξ → ℝ} (h : Integrable f μ) :
    Integrable (fun z : Ξ × Ξ => f z.1+f z.2) (μ.prod μ) ∧
    (∫ z, f z.1+f z.2 ∂μ.prod μ) = 2*(∫ z, f z ∂μ) := by
  have ha : Integrable (fun z : Ξ × Ξ => f z.1) (μ.prod μ) := by
    simpa using h.mul_prod (integrable_const (μ := μ) (1:ℝ))
  have hb : Integrable (fun z : Ξ × Ξ => f z.2) (μ.prod μ) := by
    simpa using (integrable_const (μ := μ) (1:ℝ)).mul_prod h
  refine ⟨ha.add hb,?_⟩
  rw [integral_add ha hb,integral_prod _ ha,integral_prod_symm _ hb,two_mul]
  simp

theorem spread_mixed (p v : Reference y) (hs : y.S ≤ 1) (he : 0 ≤ ε)
    (hd : ∀ i j, |p.G i j - v.G i j| ≤ ε) :
    Force.Mixed (spread p v) (512*(heatConstant 1/β)^2*ε) :=
  difference_mixed (hσ := zero_lt_one) (hu := le_rfl) p v hs he hd

theorem spread_average (p v : Reference y) (hv : v.heat = y.a) (hG : matrixCube G (1/8))
    (ha : y.a.ω = matrixSymbol G) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hd : ∀ i j, |G i j - p.G i j| ≤ ε) (hv' : v.G = G)
    (hs : y.S ≤ 1) (ht : 0 < y.S/16) (P : ProbabilityMeasure Ω)
    (hw : 0 < w) (hc : Arc.Convolution w C)
    (hm : Arc.Entries (supply P) 2 ht w y.field D) :
    (∫ p', secondCost ((supply P).prod (supply P)) (resample (spread p v)) p' ∂ρ) ≤
      y.S^6*(variationCost β*ε)*(2*(C*w^4*(D/w^6)^2)) := by
  have hh := spread_mixed p v hs he (fun i j => by rw [hv',abs_sub_comm]; exact hd i j)
  have hi := mixed_square (μ := (supply P).prod (supply P)) (resample_mixed hh)
  obtain ⟨ha',hb⟩ := weighted_square hw hc y.field_meas hm
  obtain ⟨hj,hk⟩ := mean_of_pair ha'
  rw [(mixed_integral (resample_mixed hh)).2]
  refine (integral_mono hi.integral_prod_left (hj.const_mul _) (fun z => spread_cost
    p v hv hG ha he he' hd hs ht z.1 z.2)).trans ?_
  rw [integral_const_mul,hk]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by norm_num))
    (by unfold variationCost; positivity)

end Comparison
end Critical.Shield.Reset
