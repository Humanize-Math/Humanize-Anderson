import Critical.TangentFlowWarmAdapter
import Critical.TangentFlowWarmIntegral


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmTestFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open scoped ENNReal ContinuousMap
abbrev Ends := UnitTorus × UnitTorus
abbrev Fiber := C(Ends,ℂ)
abbrev Tap := Fiber →L[ℂ] ℂ
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)

def phase (i j : I) (z : Ends) := conj (torusOperatorModeFn 1 i z.1) * torusOperatorModeFn 1 j z.2

theorem phase_norm (i j : I) (z : Ends) : ‖phase i j z‖ = 1 := by
  simp [phase,torusOperatorModeFn,norm_prod,Circle.norm_coe]

theorem phase_integrable (i j : I) (f : Fiber) :
    Integrable (fun p => phase i j p * f p) ν := by
  have hc : Continuous (phase i j) :=
    (Complex.continuous_conj.comp ((continuous_unitTorusOperatorModeFn i).comp continuous_fst)).mul
      ((continuous_unitTorusOperatorModeFn j).comp continuous_snd)
  exact (hc.mul f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def tap (i j : I) : Tap := by
  let L : Fiber →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ p, phase i j p * f p ∂ν
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply,mul_add]
        rw [integral_add (phase_integrable i j f) (phase_integrable i j g)]
      map_smul' := fun a f => by
        simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply,
          mul_left_comm (phase i j _) a,integral_const_mul] }
  refine L.mkContinuous ((ν).real Set.univ) (fun f => ?_)
  refine (norm_integral_le_of_norm_le_const (μ:=ν) (f:=fun p => phase i j p * f p)
    (C:=‖f‖) (.of_forall fun p => ?_)).trans_eq (by ring)
  rw [norm_mul,phase_norm,one_mul]
  exact f.norm_coe_le_norm _

def sample (z : Ends) : Tap := ContinuousMap.evalCLM ℂ z

theorem Represent.read {X : Tap → ℂ} (h : Represent X) (i j : I) :
    X (tap i j) = ∫ z, phase i j z * X (sample z) ∂ν := by
  obtain ⟨f,hf⟩ := h
  simp only [hf]
  rfl

theorem Represent.price {X : Tap → ℂ} (h : Represent X) (i j : I) :
    ‖X (tap i j)‖ ≤ ∫ z, ‖X (sample z)‖ ∂ν := by
  rw [h.read]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_mul,phase_norm,one_mul])

end Warm

end Critical.Tangent.Cubic
