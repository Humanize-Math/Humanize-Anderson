import Critical.AnnulusObserved

noncomputable section
namespace Critical.Shield.Method.Vary.Lens.Annular
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularIdentityInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
variable {Ω : Type} [MeasurableSpace Ω] {v R : Ω → Operator} {K : ℝ} {a L : Operator}

variable {β Z σ : ℝ} (y : Contact Ω β) (ha : Screen.Near y.a β) (hb : β ≤ 1) (hs : 0 < σ)
    {f : Fourier → ℝ} (hf : RealAxis.Controlled Z f)


include ha hb hs hf

theorem compressed_identity (z : Ω) (T : Operator) :
    fderiv ℝ (pinnedTest y.s σ f) (triple y z) (0,0,T) =
    fderiv ℝ (probe y.s σ f) (y.fixedG z) (Gauge.Shot.MotionData.sandwich (y.fixedG z) T) := by
  let l := fun V : Operator => (principal y.b.ref,y.P,V)
  let L := (0 : Operator →L[ℝ] Operator).prod
    ((0 : Operator →L[ℝ] Operator).prod (ContinuousLinearMap.id ℝ Operator))
  have hl : HasFDerivAt l L (y.b.V z) :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have he : ContDiffAt ℝ 1 (pinnedTest y.s σ f) (l (y.b.V z)) :=
    pinned_smooth y z ha hb hs hf
  have ht := (he.differentiableAt le_rfl).hasFDerivAt.comp (y.b.V z) hl
  let c := reference y ha hb
  have hd : pinnedTest y.s σ f ∘ l = probe y.s σ f ∘ green c.a c.L :=
    funext fun V => (probe_eq y.s σ f (l V)).symm
  have hg := ((smooth (c.unit z)).differentiableAt le_rfl).hasFDerivAt
  have hq : HasFDerivAt (probe y.s σ f) (fderiv ℝ (probe y.s σ f) (y.fixedG z))
      (green c.a c.L (y.b.V z)) := by
    rw [c.val]
    exact ((probe_smooth y ha hb hs hf z).differentiableAt le_rfl).hasFDerivAt
  have hr := hq.comp (y.b.V z) hg
  rw [← hd] at hr
  have hj := DFunLike.congr_fun (ht.unique hr) T
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,derivative (c.unit z),c.val] at hj
  exact hj

end Critical.Shield.Method.Vary.Lens.Annular
