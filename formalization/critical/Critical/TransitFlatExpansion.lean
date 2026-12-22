import Critical.TransitFlatInsertion
import Critical.JointMoment
import Critical.TransitEndBill

/-! An exact expansion for a mask insertion. The mask and the two
screened vectors can all vary in the same increment. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Topology ContinuousMap
local instance jumpMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

namespace Insertion
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {Φ : UnitTorusOperator}
  {a b : Z → C(UnitTorus,ℝ)} {f g p q : Z → UnitTorusL2} {ρ D H : ℝ}

def pair (L : C(UnitTorus,ℝ) →L[ℝ] UnitTorusOperator) (a : C(UnitTorus,ℝ))
    (f g : UnitTorusL2) := (⟪f,L a g⟫_ℂ).re

theorem expand (L : C(UnitTorus,ℝ) →L[ℝ] UnitTorusOperator)
    (a b : C(UnitTorus,ℝ)) (f g p q F G : UnitTorusL2)
    (hf : p-f = ρ • F) (hg : q-g = ρ • G) :
    pair L b p q - pair L a f g =
      pair L (b-a) p q + ρ * (pair L a F q + pair L a f G) := by
  have he : pair L b p q - pair L a f g =
      pair L (b-a) p q + (pair L a (p-f) q + pair L a f (q-g)) := by
    simp only [pair,map_sub,ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right,
      Complex.sub_re]
    ring
  rw [he,hf,hg]
  simp only [pair,← Complex.coe_smul, map_smul, inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.re_ofReal_mul]
  ring

def diff (ρ : ℝ) (p f : Z → UnitTorusL2) (z : Z) :=
  ρ⁻¹ • (p z - f z)

theorem layer (h : LayerMoment μ Φ b a p q D H) (M t : ℝ) :
    EndBill μ (fun z => pair (insertCLM M t Φ) (b z - a z) (p z) (q z))
      (|M/t| *(3*D*H)) := by
  refine ⟨_,h.int M t,?_,h.bound M t⟩
  filter_upwards [h.pairing M t] with z hz
  rw [pair,map_sub]
  exact hz

theorem single (h : LayerMoment μ Φ a 0 p q D H) (M t : ℝ) :
    EndBill μ (fun z => pair (insertCLM M t Φ) (a z) (p z) (q z))
      (|M/t| *(3*D*H)) := by
  simpa only [Pi.zero_apply,sub_zero] using layer h M t

end Insertion
end Critical.Shield.Method.Vary.Gauge
