import PaperAlignment.CommonAnchorHarmonic

/-! Recover the Fourier tests of the unsmoothed field at the physical heat width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorTestFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance commonAnchorTestVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩


theorem anchor_difference (P : ProbabilityMeasure Ω) (U : Reference y) (V : Reference z)
    (hσ : 0 < σ) (hu : σ ≤ 1) (p : Pair) :
    ‖anchorMean P U hσ hu p - anchorMean P V hσ hu p‖ ≤
      ∫ w, ‖anchorEntry U hσ hu w p - anchorEntry V hσ hu w p‖ ∂supply P := by
  rw [anchorMean,anchorMean,← integral_sub
    (anchor_integrable _ _ _ _ _) (anchor_integrable _ _ _ _ _)]
  exact norm_integral_le_integral_norm _

theorem AnchorShort.cosine_test (h : AnchorShort U hσ hu r C γ) (P : ProbabilityMeasure Ω)
    (hG : matrixCube G (1/8)) (hy : U.heat.ω = matrixSymbol G) (k : Grid 4) :
    Integrable (fun p => cosine G σ y.S k p * anchorMean P U hσ hu p) ρ ∧
    (∫ p, cosine G σ y.S k p * anchorMean P U hσ hu p ∂ρ).re =
      y.S^3*damp G σ y.S k*difference (U.modeAverage P U.G) k := by
  have hi := h.integrable P (cosine_continuous G σ y.S k)
    (cosine_le hσ hu hG y.positive.le k)
  simp_rw [anchorMean,← integral_const_mul]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap hi]
  simp_rw [anchor_harmonic hσ hu U hy]
  have hh (d : Grid 4) := U.measureAt_integrable P U.G d
  rw [integral_const_mul,← Complex.ofReal_mul,Complex.re_ofReal_mul,
    integral_complex_ofReal,Complex.ofReal_re]
  simp only [difference]
  rw [integral_sub (hh 0) (((hh k).add'' (hh (-k))).div_const 2),integral_div,
    integral_add (hh k) (hh (-k))]
  rfl

theorem anchor_test_comparison (hy : AnchorShort U hσ hu r C γ) (hz : AnchorShort V hσ hu r C γ)
    (P : ProbabilityMeasure Ω) (hG : matrixCube G (1/8)) (hy' : U.heat.ω = matrixSymbol G)
    (hz' : V.heat.ω = matrixSymbol G) (k : Grid 4) (ht : z.S = y.S)
    {f : Pair → ℝ} (hf : Integrable f ρ)
    (hc : ∀ p : Pair, ‖cosine G σ y.S k p‖*
      ‖anchorMean P U hσ hu p - anchorMean P V hσ hu p‖ ≤ f p) :
    y.S^3*damp G σ y.S k*|difference (U.modeAverage P U.G) k-difference (V.modeAverage P V.G) k| ≤
      ∫ p, f p ∂ρ := by
  obtain ⟨hi,he⟩ := hy.cosine_test P hG hy' k
  obtain ⟨hi',he'⟩ := hz.cosine_test P hG hz' k
  rw [ht] at hi' he'
  have hn : 0 ≤ y.S^3*damp G σ y.S k := by
    have := y.positive
    unfold damp
    positivity
  rw [← abs_of_nonneg hn,← abs_mul,mul_sub,← he,← he',← Complex.sub_re,← integral_sub hi hi']
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans
    (integral_mono ((hi.sub' hi').norm) hf (fun p => ?_)))
  rw [← mul_sub,norm_mul]
  exact hc p

end Comparison
end Critical.Shield.Reset
