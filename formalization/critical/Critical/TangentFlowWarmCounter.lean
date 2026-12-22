import Critical.TangentFlowGuardSignal
import Critical.TangentFlowWarmRestore
import Critical.TangentFlowDensity
import Critical.TangentFlowWarmCosts


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmCounterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open TwoLoop.Return.Difference.Fourth (even even_apply)
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s C : ℝ} {D : Channels Ω} {U : Tap → Slot Ω}

/-- Endpoints are paired in this order because the Hilbert-space mode is
conjugate to the Fourier character used for differentiated symbols. -/
theorem phase_diag (z : Ends) (k : I) :
    phase k k z = compactTorusCharacter 1 k (z.1-z.2) := by
  have he := torusOperatorModeFn_sub (L:=1) k z.1 (z.1-z.2)
  rw [sub_sub_cancel] at he
  have hn : ‖torusOperatorModeFn 1 k z.1‖ = 1 :=
    by simp [torusOperatorModeFn,norm_prod,Circle.norm_coe]
  rw [phase,he,← mul_assoc,Complex.conj_mul',hn]
  simp

theorem smooth_slots (μ : Measure Ω) (D : Channels Ω) (s : ℝ) :
    paired μ (slots s D) = smooth s (paired μ D) := by
  funext k
  have hl (j : I) : leg s j * leg s j = Real.exp (-(s/16)*frequency j) := by
    rw [leg,← Real.exp_add];congr 1;ring
  simp only [paired,smooth,even_apply,slots,scale,mean,← Complex.ofReal_mul,hl,
    Complex.re_ofReal_mul,opposite_frequency]
  ring

def spatialMean (μ : Measure Ω) (U : Tap → Slot Ω) (z : Ends) : ℂ :=
  avg μ (U (sample z)).tangent

def amount (μ : Measure Ω) (U : Tap → Slot Ω) (s : ℝ) :=
  ∫ z, charWeight s (z.1-z.2) * ‖spatialMean μ U z‖ ∂ν

theorem density_mean [IsFiniteMeasure μ] (h : Line μ U) (hc : amount μ U s ≤ C) :
    Density s C (fun k => (avg μ (bands U k k).tangent).re) := by
  have hh : Represent (fun a : Tap => avg μ (U a).tangent) := h.one.represent le_rfl
  have he : Continuous (spatialMean μ U) := by
    obtain ⟨f,hf⟩ := hh
    rw [show spatialMean μ U = (f : Ends → ℂ) from funext fun z => hf (sample z)]
    exact f.continuous
  refine Density.of_kernel (ν) (fun z => z.1-z.2) (spatialMean μ U)
    (measurable_fst.sub measurable_snd) he.measurable ?_ hc ?_
  · have hw : Continuous (fun z : Ends => charWeight s (z.1-z.2)) := by
      unfold charWeight;fun_prop
    exact (hw.mul he.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  intro k
  have hw : Continuous (fun z : Ends => compactTorusCharacter 1 k (z.1-z.2)) := by
    simp_rw [← phase_diag]
    exact (Complex.continuous_conj.comp ((continuous_unitTorusOperatorModeFn k).comp continuous_fst)).mul
      ((continuous_unitTorusOperatorModeFn k).comp continuous_snd)
  have hi := (he.mul hw).integrable_of_hasCompactSupport (μ:=(ν)) (HasCompactSupport.of_compactSpace _)
  unfold bands
  rw [hh.read k k]
  simp_rw [phase_diag,mul_comm (compactTorusCharacter 1 k _)]
  exact (integral_re hi).symm

end Warm

end Critical.Tangent.Cubic
