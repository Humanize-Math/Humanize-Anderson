import PaperAlignment.FormUnitTransport
import PaperAlignment.FormUnitCube
import PaperAlignment.FormSourceOutputs
import PaperAlignment.FormUnitStrong
import PaperAlignment.FormUnitError

/-! The changing fundamental cube is built into the Euclidean dilation, including zero extension. -/
noncomputable section
namespace Critical.Form.Units
open FixedMass PAM4D MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3000



open Critical.Shield.Alarm
variable {a : ℝ} (ha : 0 < a) {w v : Window} (ht : v.t = a^2*w.t) (hz : v.z = w.z)

include ha ht hz

theorem view_change (u : UnitTorusL2) :
    dilate ha (w.view u) = v.view u := by
  letI : Fact (0 < w.L) := ⟨w.lpos⟩
  letI : Fact (0 < v.L) := ⟨v.lpos⟩
  have he : a*v.L = w.L := by
    rw [Window.L,Window.L,ht,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le,
      mul_inv,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
  change dilate ha (chart w.z w.L u) = chart v.z v.L u
  rw [chart_apply,chart_apply,hz,rescale ha he]

theorem test_change (f : H) :
    w.view.adjoint (testing ha f) = v.view.adjoint f := by
  apply ext_inner_right ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,
    ← (dilate ha).inner_map_map,view_change ha ht hz,testing,dilate_inv]

theorem inverse_change (R : UnitTorusL2 →L[ℝ] UnitTorusL2) (f g : H) :
    ⟪f,inverse ha (w.view ∘L (R ∘L (w.t⁻¹ • w.view.adjoint))) g⟫_ℝ =
      ⟪f,(v.view ∘L (R ∘L (v.t⁻¹ • v.view.adjoint))) g⟫_ℝ := by
  rw [on_inverse]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ← ContinuousLinearMap.adjoint_inner_left w.view,← ContinuousLinearMap.adjoint_inner_left v.view,
    test_change ha ht hz,ht,mul_inv,map_smul,real_inner_smul_right,mul_assoc]

theorem potential_change (U : UnitTorusL2 →L[ℝ] UnitTorusL2) (f g : H) :
    ⟪transported ha (w.view ∘L (w.t • U) ∘L w.view.adjoint) f,g⟫_ℝ =
      ⟪(v.view ∘L (v.t • U) ∘L v.view.adjoint) f,g⟫_ℝ := by
  rw [paired]
  change a^2 * ⟪(w.view ∘L (w.t • U) ∘L w.view.adjoint) (testing ha f),testing ha g⟫_ℝ = _
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ← ContinuousLinearMap.adjoint_inner_right w.view,← ContinuousLinearMap.adjoint_inner_right v.view,
    test_change ha ht hz,ht,real_inner_smul_left,mul_assoc]

end Critical.Form.Units
