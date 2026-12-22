import PaperAlignment.CommonAnchorHarmonic
import PaperAlignment.CommonAnchorFall

/-! Recover the Fourier tests of the unsmoothed field at the physical heat width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorVarianceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup} {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open TwoLoop.Return.Difference.Fourth
variable {G : KineticMatrix}
variable {U : Reference y} {V : Reference z}

variable {hσ : 0 < σ} {hu : σ ≤ 1}
local instance commonAnchorVarianceVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩


open ProbabilityTheory
local notation "ν₄" => (Measure.prod ρ ρ)

theorem AnchorShort.variance (h : AnchorShort U hσ hu r C γ) (P : ProbabilityMeasure Ω)
    (hc : 0 ≤ C) :
    (∫ p, covariance (supply P) (anchorEntry U hσ hu) p ∂ν₄) =
      ((y.S^6*variance (U.measureAt U.G 0) (supply P):ℝ):ℂ) := by
  have hm := U.measureAt_integrable P U.G 0
  rw [covariance_formula _ (h.mixed hc),
    variance_eq_integral hm.aemeasurable,← integral_const_mul,← integral_complex_ofReal]
  simp_rw [anchor_mass]
  simp_rw [integral_const_mul ((y.S^3:ℝ):ℂ),integral_complex_ofReal]
  simp_rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg y.positive.le 3),mul_pow,Real.norm_eq_abs,sq_abs,← pow_mul]

theorem anchor_variance {c : ℝ} (hy : AnchorShort U hσ hu r C c) (hz : AnchorShort V hσ hu r C c)
    (P : ProbabilityMeasure Ω)
    (hf : Falls (supply P) (anchorEntry U hσ hu) r A γ)
    (hh : Falls (supply P) (anchorEntry V hσ hu) r A γ)
    (hr : 0 < r) (hC : 0 ≤ C) (hA : 0 ≤ A) (hγ : 0 < γ) (hM : 0 < M)
    (hD : 0 ≤ D) (hs : y.S = r^2) (hs' : z.S = r^2)
    (hl : Real.exp (-6*M) ≤ r^2) (hg : 84 ≤ γ*M)
    (h : ∀ p : Pair,
      (∫ w, ‖anchorEntry U hσ hu w p - anchorEntry V hσ hu w p‖ ∂supply P) ≤ r^2*D) :
    |variance (U.measureAt U.G 0) (supply P) - variance (V.measureAt V.G 0) (supply P)| ≤ variancePrice C A γ r M D := by
  have he := covariance_integral (hy.mixed hC) (hz.mixed hC) hf hh hr hA hγ hM
    (show 0 ≤ r^2*D by positivity) h
  rw [hy.variance P hC,hz.variance P hC,← Complex.ofReal_sub,hs,hs',
    ← mul_sub,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r^2)^6)] at he
  apply le_of_mul_le_mul_left _ (show 0 < (r^2)^6 by positivity)
  refine he.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (fourth_tail hl hM.le hg) (by positivity : 0 ≤ 2*A))).trans_eq ?_)
  unfold variancePrice
  ring

end Comparison
end Critical.Shield.Reset
