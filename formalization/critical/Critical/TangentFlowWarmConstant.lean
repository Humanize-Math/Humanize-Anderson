import Critical.TangentFlowWarmProduct
import Critical.TangentFlowWarmMetric


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmConstantFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local notation "Z" => UnitTorus × Ends × Ends

set_option synthInstance.maxSize 1024
variable {G : KineticMatrix} {U : Tap → Slot Ω} {V : Channels Ω} {C : ℝ}

def spatialValue (μ : Measure Ω) (U : Tap → Slot Ω) (z : Ends) : ℂ :=
  avg μ (U (sample z)).value

/-- An independent residual heat increment between the two diagonal means.
Only the values and the tangents after the two external heat factors occur. -/
theorem charge_read [IsFiniteMeasure μ] [IsProbabilityMeasure Q] (h : Line μ U)
    (hq : ∀ k, (∫ x, χ k x ∂Q) = (freeHeatSymbol s (rate G k) : ℂ)) (k : I) :
    (∫ p, charge s (spatialValue μ U) (spatialMean μ U) p * χ k (offset p)
      ∂Q.prod ((ν).prod (ν))) =
      (↑(4*s*Real.exp (-s)):ℂ) * (freeHeatSymbol s (rate G k) : ℂ) *
        (avg μ (bands U k k).value * avg μ (bands U k k).tangent) := by
  let f (z : Ends) := phase k k z * spatialValue μ U z
  let g (z : Ends) := phase k k z * spatialMean μ U z
  have he (p : Z) : charge s (spatialValue μ U) (spatialMean μ U) p * χ k (offset p) =
      (↑(4*s*Real.exp (-s)):ℂ) * (χ k p.1 * (f p.2.1 * g p.2.2)) := by
    simp only [offset,charge,f,g,compactTorusCharacter_add,phase_diag]
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_prod_mul (χ k) (fun u : Ends × Ends => f u.1*g u.2),
    integral_prod_mul f g,hq,← mul_assoc]
  unfold bands
  rw [(h.top.represent le_top).read k k,(h.one.represent le_rfl).read k k]
  rfl

private theorem residual_factor (s : ℝ) (G : KineticMatrix) (k : I) :
    Real.exp (-(s/16)*frequency k) * ((2*s*freeHeatSymbol s (matrixSymbol G k))*2) =
      4*s*Real.exp (-s) * freeHeatSymbol s (rate G k) * ((leg s k)^2*(leg s k)^2) := by
  have he : Real.exp (-(s/16)*frequency k) * freeHeatSymbol s (matrixSymbol G k) =
      Real.exp (-s) * freeHeatSymbol s (rate G k) * ((leg s k)^2*(leg s k)^2) := by
    simp only [freeHeatSymbol,rate,leg,← Real.exp_nat_mul,← Real.exp_add]
    push_cast
    congr 1
    ring
  linear_combination 4*s*he

theorem residual_read [IsFiniteMeasure μ] [IsProbabilityMeasure Q] (h : Line μ U)
    (hG : matrixCube G (1/8)) (hv : bands U = slots (radiusTime t) V)
    (hq : ∀ k, (∫ x, χ k x ∂Q) = (freeHeatSymbol (radiusTime t) (rate G k) : ℂ)) (k : I) :
    (↑(Real.exp (-(radiusTime t/16)*frequency k)):ℂ) *
      disconnected μ (matrixHeat G hG) t V k =
    ∫ p, charge (radiusTime t) (spatialValue μ U) (spatialMean μ U) p * χ k (offset p)
      ∂Q.prod ((ν).prod (ν)) := by
  rw [charge_read h hq,hv]
  have he := congrArg Complex.ofReal (residual_factor (radiusTime t) G k)
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat] at he
  simp only [disconnected,Cubic.coeff,multiplier,slots,scale,mean,Complex.ofReal_mul,Complex.ofReal_ofNat]
  change ((↑(Real.exp (-(radiusTime t/16)*frequency k)):ℂ) *
    (2*↑(radiusTime t)*↑(freeHeatSymbol (radiusTime t) (matrixSymbol G k))*
      (2*avg μ (V k k).value*avg μ (V k k).tangent))) = _
  linear_combination (avg μ (V k k).value * avg μ (V k k).tangent)*he

theorem residual_stencil [IsFiniteMeasure μ] (h : Line μ U)
    (hG : matrixCube G (1/8)) (hv : bands U = slots (radiusTime t) V)
    (hc : 2048000000*(meanWeight (radiusTime t) (spatialValue μ U) *
      amount μ U (radiusTime t)) ≤ C) :
    Stencil (radiusTime t) (2048*C)
      (smooth (radiusTime t) (fun k => (disconnected μ (matrixHeat G hG) t V k).re)) := by
  let s := radiusTime t
  let f := spatialValue μ U
  let g := spatialMean μ U
  have hf : Continuous f := by
    obtain ⟨v,hv⟩ := h.top.represent le_top
    rw [show f = (v : Ends → ℂ) from funext fun z => hv (sample z)]
    exact v.continuous
  have hg : Continuous g := by
    obtain ⟨v,hv⟩ := h.one.represent le_rfl
    rw [show g = (v : Ends → ℂ) from funext fun z => hv (sample z)]
    exact v.continuous
  obtain ⟨Q,hQ,hq⟩ := increments hG (pos t).le
  let ρ := Q.prod ((ν).prod (ν))
  have ho : Continuous offset := by unfold offset;fun_prop
  have hr : Continuous (charge s f g) := by unfold charge;fun_prop
  have hw : Continuous (fun p => charWeight s (offset p)) := by unfold charWeight;fun_prop
  refine Density.stencil (Density.of_kernel ρ offset (charge s f g)
    ho.measurable hr.measurable
    ((hw.mul hr.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((charge_weight (pos t) hf hg (weight_moment hG (pos t) hq)).trans hc) ?_) (pos t)
  intro k
  have hi := (hr.mul ((char_cont k).comp ho)).integrable_of_hasCompactSupport
    (μ:=ρ) (HasCompactSupport.of_compactSpace _)
  refine Eq.trans ?_ (integral_re hi).symm
  exact (Complex.re_ofReal_mul _ _).symm.trans
    (congrArg Complex.re (residual_read h hG hv hq k))

end Warm

end Critical.Tangent.Cubic
