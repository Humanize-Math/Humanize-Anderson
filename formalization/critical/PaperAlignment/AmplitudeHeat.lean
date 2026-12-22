import PaperAlignment.AmplitudeProbes
import Critical.AlarmMoveTest

/-! Skew-coordinate substitution for the actual periodic kernels and masks. -/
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
def measurableAction : UnitTorus ≃ᵐ UnitTorus where
  toEquiv := r.equiv _
  measurable_toFun := r.act_preserving.measurable
  measurable_invFun := r.back.act_preserving.measurable

theorem integral_action {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : UnitTorus → X) :
    (∫ y, f (r.act y) ∂(volume : Measure UnitTorus)) = ∫ y, f y := by
  have he : MeasurePreserving (measurableAction r) volume volume := r.act_preserving
  exact he.integral_comp' f

theorem heat_action (x : UnitTorus) (t : ℝ) :
    compactTorusHeat4 1 t (r.act x) = compactTorusHeat4 1 t x := by
  obtain ⟨y,rfl⟩ : ∃ y, torusProjection4 1 y = x := ⟨_,torusProjection4_representative 1 x⟩
  rw [r.act_proj,compactTorusHeat4_projection,compactTorusHeat4_projection]
  unfold periodHeat4Real periodHeat4 periodize
  rw [← (r.equiv ℤ).tsum_eq (f := fun k =>
    ENNReal.ofReal (euclideanHeat4 t (r.act y + gridPoint 1 k)))]
  congr 1
  apply tsum_congr
  intro k
  change ENNReal.ofReal (euclideanHeat4 t (r.act y + gridPoint 1 (r.act k))) = _
  rw [← r.act_grid,← r.act_add]
  simp only [euclideanHeat4,r.act_sq]

theorem cut_action (x y : UnitTorus) (t : ℝ) :
    Seed.χ t (r.act x,r.act y) = Seed.χ t (x,y) := by
  simp only [Seed.χ]
  conv_rhs => rw [← Equiv.prod_comp r.1]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Axes.act]
  cases r.2 i <;> simp

theorem mask_action {Z : Type} [MeasurableSpace Z] (b : Choice Z)
    (d : Density) (hd : SymmetricKernel d.φ) {w : ℝ} (hw : 0 < w)
    (η : Z → C(UnitTorus, ℝ)) {u v : Z}
    (h : ∀ y, b.F v (r.back.act y) = b.F u y)
    (hη : ∀ x, η v x = η u (r.act x)) (x : UnitTorus) :
    b.mask d hw η v x = b.mask d hw η u (r.act x) := by
  have he : b.smooth d hw v x = b.smooth d hw u (r.act x) := by
    unfold Choice.smooth
    conv_rhs => rw [← integral_action r]
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    have hf := h (r.act y)
    rw [r.back_act] at hf
    dsimp only
    rw [d.formula,d.formula,← r.act_sub,periodic_action r hd,hf]
  simp only [Choice.mask,ContinuousMap.coe_mk,he,hη]

end Critical.Amplitude
