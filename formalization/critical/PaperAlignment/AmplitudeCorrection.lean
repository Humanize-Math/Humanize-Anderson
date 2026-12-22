import PaperAlignment.AmplitudeHeat

/-! Equivariance of a complete insertion follows at the operator level,
using the actual cut heat kernel and its adjoint. -/
noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 760000

open TwoLoop.Return.Difference TwoLoop.Physical Tangent.Match Lifts
open Shield.Pulse
open scoped InnerProductSpace
open Tangent.FreeSum TopologicalSpace
open scoped ContinuousMap
open Shield Shield.Alarm Seed
variable {β : ℝ} {s : Setup β} {m : Method s} (r : Axes)
open Screen

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (l : CutLayer Ω n)

theorem pull_twice (f : UnitTorusL2) : r.pull (r.back.pull f) = f := by
  apply Lp.ext
  filter_upwards [r.pull_coe (r.back.pull f),r.act_preserving.quasiMeasurePreserving.ae
    (r.back.pull_coe f)] with x hx hy
  rw [hx,hy,r.back_act]

private theorem cut_kernel (f : UnitTorusL2) :
    ⇑(l.Φ f) =ᵐ[(volume : Measure UnitTorus)]
      boundedIntegralKernelFn volume (CutHeat.kernel l.σ l.χ) f := by
  unfold CutLayer.Φ CutHeat.operator
  exact boundedIntegralKernelOperator_coe _ _ _ _

theorem cut_operator (hc : ∀ x y, l.χ (r.act x,r.act y) = l.χ (x,y)) (f : UnitTorusL2) :
    l.Φ (r.pull f) = r.pull (l.Φ f) := by
  apply Lp.ext
  filter_upwards [cut_kernel l (r.pull f),r.pull_coe (l.Φ f),
    r.act_preserving.quasiMeasurePreserving.ae (cut_kernel l f)] with x hx ht hy
  rw [hx,ht,hy]
  unfold boundedIntegralKernelFn
  conv_rhs => rw [← integral_action r]
  apply integral_congr_ae
  filter_upwards [r.pull_coe f] with y hf
  have he : CutHeat.kernel l.σ l.χ (r.act x,r.act y) = CutHeat.kernel l.σ l.χ (x,y) := by
    simp only [CutHeat.kernel,hc,torusHeatKernel,← r.act_sub,heat_action]
  rw [hf,he]

theorem cut_adjoint (hc : ∀ x y, l.χ (r.act x,r.act y) = l.χ (x,y)) (f : UnitTorusL2) :
    l.Φ.adjoint (r.pull f) = r.pull (l.Φ.adjoint f) := by
  apply ext_inner_right ℂ
  intro v
  obtain ⟨x,rfl⟩ : ∃ x, r.pull x = v := ⟨_,pull_twice r v⟩
  rw [ContinuousLinearMap.adjoint_inner_left,cut_operator r l hc,
    LinearIsometry.inner_map_map,LinearIsometry.inner_map_map,
    ContinuousLinearMap.adjoint_inner_left]

theorem complete_insertion {x y : Ω}
    (hc : ∀ u v, l.χ (r.act u,r.act v) = l.χ (u,v))
    (hk : ∀ f, l.K (fun _ => true) y (r.pull f) = r.pull (l.K (fun _ => true) x f))
    (f : UnitTorusL2) :
    l.U (fun _ => true) y (r.pull f) = r.pull (l.U (fun _ => true) x f) := by
  simp only [CutLayer.U,correction,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    cut_operator r l hc,hk,cut_adjoint r l hc,map_smul]

#print axioms complete_insertion
end Critical.Amplitude
