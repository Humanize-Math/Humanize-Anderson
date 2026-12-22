import Critical.TangentFlowDensityPair
import Critical.TangentFlowWarmDuo


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmDuoMeasureFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 512
open scoped ENNReal ContinuousMap
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local notation "π₄" => Measure.prod (ν) (ν)
local notation "χ" => compactTorusCharacter 1
variable {U : Tap → Slot Ω} {V : Channels Ω} {C s : ℝ}

def charge₂ (μ : Measure Ω) (U : Tap → Slot Ω) (s : ℝ) :=
  ∫ z, charWeight s (z.1.1-z.2.2)*‖duo μ U U z‖ ∂π₄

theorem phase_cross (z : Ends × Ends) (k l : I) :
    phase k l z.1 * phase l k z.2 = χ l (z.2.1-z.1.2) * χ k (z.1.1-z.2.2) := by
  rw [← phase_diag (z.2.1,z.1.2),← phase_diag (z.1.1,z.2.2)]
  unfold phase
  ring

theorem char_cont (k : I) : Continuous (χ k) := by
  have hc : Continuous (phase k k) :=
    (Complex.continuous_conj.comp ((continuous_unitTorusOperatorModeFn k).comp continuous_fst)).mul
      ((continuous_unitTorusOperatorModeFn k).comp continuous_snd)
  simpa only [Function.comp_def,phase_diag,sub_zero] using
    hc.comp (continuous_id.prodMk (continuous_const (y:=(0:UnitTorus))))

theorem density_duo [IsFiniteMeasure μ] (h : Line μ U) (hc : charge₂ μ U s ≤ s*C)
    (l : I) : Density s (s*C) (fun k => (d2 μ (bands U k l) (bands U l k)).re) := by
  let c (z : Ends × Ends) := duo μ U U z * χ l (z.2.1-z.1.2)
  let q (z : Ends × Ends) := z.1.1-z.2.2
  have hq : Continuous q := continuous_fst.fst.sub continuous_snd.snd
  have hy : Continuous c := (continuous_duo h h).mul
    ((char_cont l).comp (continuous_snd.fst.sub continuous_fst.snd))
  have hw : Continuous (fun z => charWeight s (q z)) := by unfold charWeight;fun_prop
  refine Density.of_kernel (π₄) q c hq.measurable hy.measurable
    ((hw.mul hy.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_ ?_
  · simpa only [c,q,norm_mul,compactTorusCharacter_norm,mul_one] using hc
  intro k
  have hp := (hy.mul ((char_cont k).comp hq)).integrable_of_hasCompactSupport
    (μ:=(π₄)) (HasCompactSupport.of_compactSpace _)
  rw [line_duo h h k l l k]
  have he (z : Ends × Ends) :
      phase k l z.1 * (phase l k z.2 * duo μ U U z) = c z * χ k (q z) := by
    rw [← mul_assoc,phase_cross];unfold c q;ring
  simp_rw [he]
  exact (integral_re hp).symm

theorem discounted [IsFiniteMeasure μ] (h : Line μ U) (hv : bands U = slots s V)
    (hs : 0 < s) (hc : charge₂ μ U s ≤ s*C) (l : I) :
    Stencil s (2048*(s*C))
      (smooth s (fun k => damping s l * (d2 μ (V k l) (V l k)).re)) := by
  have hm := (density_duo h hc l).stencil hs
  rw [hv] at hm
  let r := Real.exp (-(s/16))
  have hr : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he := (hm.scale (Real.exp_pos (-(s/16))).le).weaken hs.le
    (mul_le_of_le_one_left hm.positive hr)
  refine Eq.mp (congrArg (Stencil s (2048*(s*C))) (funext ?_)) he
  intro k
  simp only [slots,marked_two,← Complex.ofReal_mul,Complex.re_ofReal_mul,smooth]
  have hd : r * (leg s k * leg s l * (leg s l * leg s k)) =
      Real.exp (-(s/16)*frequency k)*damping s l := by
    unfold r leg damping
    rw [matrixSymbol_one]
    change _ = _ * Real.exp (-(s/16)*(1+frequency l))
    simp only [← Real.exp_add]
    congr 1;ring
  rw [← mul_assoc,hd,mul_assoc]
end Warm

end Critical.Tangent.Cubic
