import PaperAlignment.FixedRebase
import Critical.AnnulusSensor
import Critical.FastRows

/-! A sensor of the original inverse, evaluating a prescribed *other*
screen. The derivative acts on arbitrary operator increments. -/
noncomputable section
namespace Critical.LinearFlow.Meter.Rebase
open PAM4D FixedMass MeasureTheory Modes Readout
open scoped FixedMass InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "Op" => UnitTorusOperator
set_option maxHeartbeats 480000
variable {X R S R' S' : Op} {H : ℝ} {e : UnitTorusL2}
  {Z : Type} [MeasurableSpace Z] {r : ℝ}

def read (X : Op) (e : UnitTorusL2) (r : ℝ) (V : Op) := diagonal e r (changeRef X V)

def layer (X : Op) (e : UnitTorusL2) (r : ℝ) (V : Op) := fderiv ℝ (read X e r) V

def probe (e : UnitTorusL2) : Op →L[ℝ] ℝ :=
  Complex.reCLM.comp (((innerSL ℂ e).comp
    (ContinuousLinearMap.apply ℂ UnitTorusL2 e)).restrictScalars ℝ)

namespace Related
variable (h : Related X R S)
include h

theorem read_smooth (e : UnitTorusL2) (r : ℝ) :
    ContDiffAt ℝ 1 (read X e r) R :=
  (contDiffAt_const.mul ((probe e).contDiff.contDiffAt.comp R h.smooth)).sub contDiffAt_const

theorem layer_apply (e : UnitTorusL2) (r : ℝ) (T : Op) :
    layer X e r R T = r^2 * entry e ((1-S*X)*T*(1-X*S)) := by
  have ht := (((probe e).hasFDerivAt.comp R
    (h.smooth.differentiableAt le_rfl).hasFDerivAt).const_smul (r^2)).sub_const r
  change HasFDerivAt (read X e r) _ R at ht
  rw [layer,ht.fderiv,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,h.derivative]
  rfl

omit h in
private theorem shield (hs : ‖S‖ * ‖X‖ ≤ 1) : ‖(1:Op)-S*X‖ ≤ 2 :=
  (norm_sub_le _ _).trans ((add_le_add (show ‖(1:Op)‖ ≤ 1 from ContinuousLinearMap.norm_id_le) ((norm_mul_le _ _).trans hs)).trans
    (by norm_num))

omit h in
private theorem sandwich (hs : ‖S‖ * ‖X‖ ≤ 1) (hs' : ‖S'‖ * ‖X‖ ≤ 1) (T : Op) :
    ‖(1-S*X)*T*(1-X*S')‖ ≤ 4*‖T‖ := by
  refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (shield hs) (norm_nonneg _)))
    (shield (by rwa [mul_comm] : ‖X‖*‖S'‖ ≤ 1)) (norm_nonneg _) (by positivity)).trans_eq ?_)
  ring

theorem layer_bound (he : ‖e‖ = 1) (hs : ‖S‖ * ‖X‖ ≤ 1) :
    ‖layer X e r R‖ ≤ 4*r^2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro T
  rw [h.layer_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left ((entry_le _ he _).trans (sandwich hs hs T))
    (sq_nonneg _)).trans_eq (by ring)

theorem read_gap (h' : Related X R' S') (he : ‖e‖ = 1)
    (hs : ‖S‖ * ‖X‖ ≤ 1) (hs' : ‖S'‖ * ‖X‖ ≤ 1) :
    dist (read X e r R) (read X e r R') ≤ 4*r^2 * dist R R' := by
  rw [Real.dist_eq,dist_eq_norm,read,read,h.value,h'.value,diagonal,diagonal,
    sub_sub_sub_cancel_right,←mul_sub,←entry_sub,abs_mul,abs_of_nonneg (sq_nonneg _),h.sub h']
  exact (mul_le_mul_of_nonneg_left ((entry_le _ he _).trans (sandwich hs hs' _))
    (sq_nonneg _)).trans_eq (by ring)
end Related

def sensor {R S : Z → Op} {F : Z → ℝ} (h : ∀ z, Related X (R z) (S z))
    (he : ‖e‖ = 1) (hs : ∀ z, ‖S z‖ * ‖X‖ ≤ 1)
    (hf : ∀ z, F z = diagonal e r (S z))
    (hb : ∀ z, ‖S z‖ ≤ H) : Tangent.Sensor R F (fun z => layer X e r (R z)) where
  read := read X e r
  actual z := by rw [hf,read,(h z).value]
  smooth z := (h z).read_smooth _ _
  derivative z := (((h z).read_smooth e r).differentiableAt le_rfl).hasFDerivAt
  bound := by
    refine ⟨r^2*H+|r|,fun z => ?_⟩
    rw [hf,Real.norm_eq_abs,diagonal]
    refine (abs_sub ..).trans (add_le_add ?_ le_rfl)
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((entry_le _ he _).trans (hb z)) (sq_nonneg _)
  lip := by
    refine ⟨⟨4*r^2,by positivity⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
    rintro _ ⟨z,rfl⟩ _ ⟨w,rfl⟩
    exact (h z).read_gap (h w) he (hs z) (hs w)

end Critical.LinearFlow.Meter.Rebase
