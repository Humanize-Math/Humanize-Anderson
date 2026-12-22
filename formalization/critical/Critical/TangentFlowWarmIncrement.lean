import Critical.TangentFlowWarmGaussian
import Critical.LoopAxis
import FixedMass.ScreeningCorrectionKernelDecay


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmIncrementFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

open TwoLoop.Return.Difference (axis freq_sq unit_range)

variable {G : KineticMatrix} {s : ℝ} {Q : Measure UnitTorus}

private theorem rate_double (G : KineticMatrix) (k : I) :
    rate G (k+k) = 4*rate G k := by
  have he (i : Fin 4) : periodicFrequency 1 (k+k) i = 2*periodicFrequency 1 k i := by
    simp only [periodicFrequency,gridPoint,Pi.add_apply,Int.cast_add]
    ring
  have hf : frequency (k+k) = 4*frequency k := by
    change squareSum (periodicFrequency 1 (k+k)) = 4*squareSum (periodicFrequency 1 k)
    simp only [squareSum,he,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have ht : matrixForm G (periodicFrequency 1 (k+k)) =
      4*matrixForm G (periodicFrequency 1 k) := by
    simp only [matrixForm,he,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [rate,rate,matrixSymbol,matrixSymbol,hf,ht]
  ring

private theorem rate_axis (hG : matrixCube G (1/8)) (i : Fin 4) :
    0 ≤ rate G (axis i) ∧ rate G (axis i) ≤ 128 := by
  obtain ⟨hl,hu⟩ := hG.elliptic (periodicFrequency 1 (axis i))
  have hs : frequency (axis i) = TwoLoop.Return.Difference.unit := freq_sq i
  rw [freq_sq] at hl hu
  rw [rate,matrixSymbol,hs]
  constructor <;> linarith only [hl,hu,unit_range.1,unit_range.2]

private theorem char_fourth_power (k : I) (x : UnitTorus) :
    ‖χ k x-1‖^4 = 6 - 8*(χ k x).re + 2*(χ (k+k) x).re := by
  have hz : Complex.normSq (χ k x) = 1 := by
    rw [← Complex.sq_norm,compactTorusCharacter_norm,one_pow]
  rw [Complex.normSq_apply] at hz
  have he : ‖χ k x-1‖^2 = 2*(1-(χ k x).re) := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,sub_zero]
    nlinarith only [hz]
  rw [show ‖χ k x-1‖^4 = (‖χ k x-1‖^2)^2 by ring,he,compactTorusCharacter_add_modes,Complex.mul_re]
  nlinarith only [hz]

theorem char_moment [IsProbabilityMeasure Q] (hG : matrixCube G (1/8)) (hs : 0 < s)
    (h : ∀ k, (∫ x, χ k x ∂Q) = (freeHeatSymbol s (rate G k) : ℂ))
    (i : Fin 4) :
    (∫ x, ‖χ (axis i) x-1‖^4 ∂Q) ≤ 196608*s^2 := by
  let k := axis i
  have hi (l : I) := (char_cont l).integrable_of_hasCompactSupport (μ:=Q)
    (HasCompactSupport.of_compactSpace _)
  have he (l : I) : (∫ x, (χ l x).re ∂Q) = freeHeatSymbol s (rate G l) := by
    refine (integral_re (hi l)).trans ?_
    rw [h];rfl
  change (∫ x, ‖χ k x-1‖^4 ∂Q) ≤ _
  simp_rw [char_fourth_power]
  have hu : Integrable (fun x => 8*(χ k x).re) Q := (hi k).re.const_mul 8
  have hv : Integrable (fun x => 2*(χ (k+k) x).re) Q := (hi (k+k)).re.const_mul 2
  have hw : Integrable (fun x => 6-8*(χ k x).re) Q := (integrable_const _).sub hu
  rw [integral_add hw hv,integral_sub (integrable_const _) hu,
    integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,integral_const_mul,integral_const_mul,he,he,rate_double]
  have hw : freeHeatSymbol s (4*rate G k) = freeHeatSymbol s (rate G k)^4 := by
    rw [freeHeatSymbol,freeHeatSymbol,← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [hw]
  let x := freeHeatSymbol s (rate G k)
  have h₀ : 0 < x := Real.exp_pos _
  have hx : x ≤ 1 := Real.exp_le_one_iff.mpr
    (by unfold k; nlinarith only [mul_nonneg hs.le (rate_axis hG i).1])
  have hd : 1-x ≤ 128*s := by
    unfold x freeHeatSymbol k
    linarith only [Real.add_one_le_exp (-s*rate G (axis i)),
      mul_le_mul_of_nonneg_left (rate_axis hG i).2 hs.le]
  change 6 - 8*x + 2*x^4 ≤ _
  calc
    _ = (1-x)^2*(6+4*x+2*x^2) := by ring
    _ ≤ (128*s)^2*12 := mul_le_mul
      (pow_le_pow_left₀ (sub_nonneg.mpr hx) hd 2)
      (by nlinarith only [hx,mul_le_mul_of_nonneg_right hx h₀.le])
      (by positivity) (sq_nonneg _)
    _ = _ := by ring

end Warm

end Critical.Tangent.Cubic
