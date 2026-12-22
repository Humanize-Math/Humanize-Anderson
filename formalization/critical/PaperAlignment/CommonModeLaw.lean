import PaperAlignment.CommonModeMean

/-! Recover the Fourier tests of the unsmoothed field at the physical heat width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open TwoLoop.Return.Difference.Fourth
variable {G : KineticMatrix}

local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {hσ : 0 < σ} {hu : σ ≤ 1}


def sampleMean (P : ProbabilityMeasure Ω) (y : Contact (Space Ω) β)
    (hσ : 0 < σ) (hu : σ ≤ 1) (p : Pair) :=
  ∫ w, paperHeatEntry y hσ hu w p ∂supply P

theorem sample_difference (P : ProbabilityMeasure Ω) (y z : Contact (Space Ω) β)
    (hσ : 0 < σ) (hu : σ ≤ 1) (p : Pair) :
    ‖sampleMean P y hσ hu p - sampleMean P z hσ hu p‖ ≤
      ∫ w, ‖paperHeatEntry y hσ hu w p - paperHeatEntry z hσ hu w p‖ ∂supply P := by
  rw [sampleMean,sampleMean,paperHeatEntry,paperHeatEntry,← integral_sub
    (legEntry_integrable _ _ _ _) (legEntry_integrable _ _ _ _)]
  exact norm_integral_le_integral_norm _

theorem Bounded.cosine_test (h : Bounded y hσ hu C) (P : ProbabilityMeasure Ω)
    (hG : matrixCube G (1/8)) (hy : y.a.ω = matrixSymbol G) (k : Grid 4) :
    Integrable (fun p => cosine G σ y.S k p * sampleMean P y hσ hu p) ρ ∧
    (∫ p, cosine G σ y.S k p * sampleMean P y hσ hu p ∂ρ).re =
      y.S^3*damp G σ y.S k*difference (diagonalMean P y) k := by
  have hi := h.integrable P (cosine_continuous G σ y.S k)
    (cosine_le hσ hu hG y.positive.le k)
  simp_rw [sampleMean,← integral_const_mul]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap hi]
  simp_rw [harmonic_formula hσ hu y hy]
  rw [integral_const_mul,← Complex.ofReal_mul,Complex.re_ofReal_mul,h.harmonic_mean]

theorem test_comparison (hy : Bounded y hσ hu C) (hz : Bounded z hσ hu C)
    (P : ProbabilityMeasure Ω) (hG : matrixCube G (1/8)) (hy' : y.a.ω = matrixSymbol G)
    (hz' : z.a.ω = matrixSymbol G) (k : Grid 4) (ht : z.S = y.S)
    {f : Pair → ℝ} (hf : Integrable f ρ)
    (hc : ∀ p : Pair, ‖cosine G σ y.S k p‖*
      ‖sampleMean P y hσ hu p - sampleMean P z hσ hu p‖ ≤ f p) :
    y.S^3*damp G σ y.S k*|difference (diagonalMean P y) k-difference (diagonalMean P z) k| ≤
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
