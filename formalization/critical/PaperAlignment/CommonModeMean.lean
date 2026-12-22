import PaperAlignment.CommonTesting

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


def Bounded (y : Contact (Space Ω) β) (hσ : 0 < σ) (hu : σ ≤ 1) (C : ℝ) :=
  ∀ (w : Space Ω) (p : Pair), ‖paperHeatEntry y hσ hu w p‖ ≤ C

theorem Bounded.integrable (h : Bounded y hσ hu C) (P : ProbabilityMeasure Ω)
    {f : Pair → ℂ} (hf : Continuous f) (hf' : ∀ p, ‖f p‖ ≤ 2) :
    Integrable (Function.uncurry (fun w p => f p * paperHeatEntry y hσ hu w p))
      ((supply P).prod ρ) := by
  refine .mono' (integrable_const (2*C)) ?_ (.of_forall fun z => ?_)
  · exact ((measurable_uncurry_of_continuous_of_measurable
      (fun w => hf.mul (smear_continuous hσ hu y w))
      (fun p => measurable_const.mul (smear_measurable hσ hu y p))).comp measurable_swap).aestronglyMeasurable
  change ‖f z.2 * paperHeatEntry y hσ hu z.1 z.2‖ ≤ 2*C
  rw [norm_mul]
  exact mul_le_mul (hf' _) (h _ _) (norm_nonneg _) (by norm_num)

theorem Bounded.diagonal (h : Bounded y hσ hu C) (P : ProbabilityMeasure Ω) (k : Grid 4) :
    Integrable (fun w => torusOperatorKernelCoeff (y.field w) k k) (supply P) := by
  have hi := (h.integrable P (wave_continuous k)
    (fun p => by rw [wave_norm]; norm_num)).integral_prod_left
  let c : ℂ := ((y.S^3:ℝ):ℂ)*(Real.exp (-(2*σ*y.S)*(y.a.ω k-1)):ℂ)
  have hc : c ≠ 0 := by
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ y.positive.ne'))
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  refine (hi.const_mul c⁻¹).congr (.of_forall fun w => ?_)
  change c⁻¹ * (∫ p, wave k p * paperHeatEntry y hσ hu w p ∂ρ) = _
  rw [Comparison.diagonal,inv_mul_cancel_left₀ hc]

def diagonalMean (P : ProbabilityMeasure Ω) (y : Contact (Space Ω) β) (k : Grid 4) :=
  ∫ w, TwoLoop.Physical.obs k (y.field w) ∂supply P

def difference (f : Grid 4 → ℝ) (k : Grid 4) := f 0 - (f k + f (-k))/2

theorem Bounded.harmonic_mean (h : Bounded y hσ hu C) (P : ProbabilityMeasure Ω)
    (k : Grid 4) :
    (∫ w, harmonic (y.field w) k ∂supply P).re = difference (diagonalMean P y) k := by
  have hi := h.diagonal P
  have he (d : Grid 4) :
      (∫ w, torusOperatorKernelCoeff (y.field w) d d ∂supply P).re = diagonalMean P y d :=
    (integral_re (hi d)).symm
  simp only [harmonic]
  rw [integral_sub (hi _) (((hi _).add'' (hi _)).div_const _),
    integral_div,integral_add (hi _) (hi _),Complex.sub_re,Complex.div_ofNat_re,Complex.add_re,
    he,he,he]
  rfl

end Comparison
end Critical.Shield.Reset
