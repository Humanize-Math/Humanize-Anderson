import Critical.AnnulusContact
import Critical.TransitFreezeMotion

noncomputable section
namespace Critical.Shield.Method.Vary.Lens.Annular
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularStillInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
variable {Ω : Type} [MeasurableSpace Ω] {v R : Ω → Operator} {K : ℝ} {a L : Operator}

variable {β Z σ : ℝ} (y : Contact Ω β) (ha : Screen.Near y.a β) (hb : β ≤ 1) (hs : 0 < σ)
    {f : Fourier → ℝ} (hf : RealAxis.Controlled Z f)
local notation "F" => Screen.iso.F (Contact.s y)

private theorem product {U V : Operator} {u w : ℝ} (hu : ‖U‖ ≤ u) (hw : ‖V‖ ≤ w) :
    ‖U * V‖ ≤ u*w :=
  (norm_mul_le _ _).trans (mul_le_mul hu hw (norm_nonneg _) ((norm_nonneg _).trans hu))

def stillRate (β σ : ℝ) : ℝ := ‖image‖ * ((σ⁻¹)^2*(8/β)^2)

theorem factor_norm : ‖F‖ ≤ 4/y.S := by
  rw [← (exterior_pair Screen.iso y.s).1]
  have hu : ‖(torusFourierHeat (L := 1) _ (Gauge.Shot.warm_pos y.positive).le : Operator)‖ ≤ 1 :=
    torusFourierHeat_norm_le _ _
  exact (product hu (exterior_norm Screen.iso y.s)).trans_eq (one_mul _)

include ha hb hs

theorem terminal_lip (z z' : Ω) :
    ‖terminal y.s σ (triple y z) - terminal y.s σ (triple y z')‖ ≤
      ((σ⁻¹)^2*(8/β)^2) * ‖y.b.V z-y.b.V z'‖ := by
  let d := endModel y ha hb
  let T := d.atDamping σ
  have he : T z - T z' = T z * (d.V z'-d.V z) * T z' := by
    refine inverse_step (d.atDamping_spec σ hs z) (d.atDamping_spec σ hs z') ?_
    intro x
    simp only [RealAxis.damp,LinearMap.sub_apply,Sample.A,ContinuousLinearMap.sub_apply,
      LinearMap.add_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,Submodule.subtype_apply]
    abel
  have hd : ‖d.V z'-d.V z‖ ≤ 4/y.S*((y.S/(β/2))^2*‖y.b.V z-y.b.V z'‖)*(4/y.S) := by
    change ‖-(F * (y.fixedG z' - Screen.iso.shortGreen y.s) * F) -
      -(F * (y.fixedG z - Screen.iso.shortGreen y.s) * F)‖ ≤ _
    rw [neg_sub_neg,← sub_mul,← mul_sub,sub_sub_sub_cancel_right]
    exact product (product (factor_norm y) ((reference y ha hb).lip z z')) (factor_norm y)
  rw [← (terminal_damp y z ha hb hs).2,← (terminal_damp y z' ha hb hs).2,he]
  refine (product (product (d.atDamping_norm σ hs z) hd) (d.atDamping_norm σ hs z')).trans_eq ?_
  have hpos := y.positive
  have hp := y.pos
  field_simp
  ring

theorem terminal_gradient (z : Ω) (U : Operator) :
    ‖fderiv ℝ (terminal y.s σ) (triple y z) (0,0,U)‖ ≤
      ((σ⁻¹)^2*(8/β)^2) * ‖U‖ := by
  have h₁ := terminal_spec y z ha hb
  have h₂ := terminal_damp y z ha hb hs
  have hi : Pin.hit (triple y z) (0,0,U) y.s = U * y.fixedG z := by
    change ((0 : Operator) + U*free.G)*Ring.inverse (terminalFactor y.s (triple y z)) = _
    rw [zero_add,mul_assoc,h₁.2]
    rfl
  rw [Pin.derivative _ _ _ _ h₁.1 h₂.1 ((terminal_smooth y z ha hb hs).differentiableAt le_rfl),
    hi,← h₂.2,← h₁.2,norm_neg]
  have hu := (endModel y ha hb).atDamping_norm σ hs z
  have hg := (y.fixed_spec ha hb z).2
  have hv := factor_norm y
  refine (product (product (product (product (product hu hv) hg)
    (product (le_refl ‖U‖) hg)) hv) hu).trans_eq ?_
  have hpos := y.positive
  have hp := y.pos
  field_simp
  ring


include hf
theorem test_cost (z : Ω) (U : Operator) :
    ‖fderiv ℝ (pinnedTest y.s σ f) (triple y z) (0,0,U)‖ ≤ stillRate β σ * ‖U‖ := by
  have hh : ContDiff ℝ 1 f := hf.smooth.of_le (by simp)
  have hc := (terminal_smooth y z ha hb hs).differentiableAt le_rfl
  have ht := ((hh.differentiable le_rfl _).hasFDerivAt.comp (triple y z)
    (image.hasFDerivAt.comp (triple y z) hc.hasFDerivAt)).fderiv
  unfold pinnedTest
  change ‖fderiv ℝ (f ∘ image ∘ terminal y.s σ) _ _‖ ≤ _
  rw [ht,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,Real.norm_eq_abs,
    stillRate,mul_assoc]
  exact (scalar_cost hf _ _).trans (mul_le_mul_of_nonneg_left
    (terminal_gradient y ha hb hs z U) (norm_nonneg image))

theorem test_lip (z z' : Ω) :
    dist (pinnedTest y.s σ f (triple y z)) (pinnedTest y.s σ f (triple y z')) ≤
      stillRate β σ * dist (y.b.V z) (y.b.V z') := by
  rw [Real.dist_eq]
  refine (hf.lip _ _).trans ?_
  rw [dist_eq_norm,dist_eq_norm,← map_sub,stillRate,mul_assoc]
  exact (image.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (terminal_lip y ha hb hs z z') (norm_nonneg image))

end Critical.Shield.Method.Vary.Lens.Annular
