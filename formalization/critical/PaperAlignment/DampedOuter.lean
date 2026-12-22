import PaperAlignment.DampedPinned
import Critical.AnnulusIdentity

/-! The bounded test is a smooth sensor of the screened inverse. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Lens.Scalar
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance scalarOuterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {β σ : ℝ} (f : UnitTorusL2)
open Annular

def read (s σ : ℝ) (f : UnitTorusL2) := test f ∘ out s σ
def price (t σ : ℝ) (f : UnitTorusL2) := ‖f‖^2 * ((σ⁻¹)^2*(4/t)^2)

theorem read_eq (s σ : ℝ) (p : Triple) : read s σ f (terminalGreen s p) = pinned s σ f p := by
  simp only [read,pinned,Function.comp_apply,out_eq]

variable (y : Contact Ω β) (ha : Screen.Near y.a β) (hb : β ≤ 1) (hs : 0 < σ)
include ha hb hs

theorem ok (z : Ω) : 0 ≤ (entry f (out y.s σ (y.fixedG z))).im := by
  rw [(terminal_spec y z ha hb).2,out_eq]
  exact admissible f y ha hb hs z

theorem read_smooth (z : Ω) : ContDiffAt ℝ 1 (read y.s σ f) (y.fixedG z) :=
  (test_smooth f (ok f y ha hb hs z)).comp _ (outer_smooth y ha hb hs z)

theorem read_cost (z : Ω) :
    ‖fderiv ℝ (read y.s σ f) (y.fixedG z)‖ ≤ price y.S σ f := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold price;positivity) ?_
  intro T
  have hc := (outer_smooth y ha hb hs z).differentiableAt le_rfl
  have hu := ok f y ha hb hs z
  have hd := (test_smooth f hu).differentiableAt le_rfl
  rw [read,fderiv_comp _ hd hc,ContinuousLinearMap.comp_apply,price,mul_assoc]
  exact (test_deriv f hu _).trans (mul_le_mul_of_nonneg_left
    (outer_deriv y ha hb hs z T) (sq_nonneg _))

theorem read_gap (z z' : Ω) :
    dist (read y.s σ f (y.fixedG z)) (read y.s σ f (y.fixedG z')) ≤
      price y.S σ f * dist (y.fixedG z) (y.fixedG z') := by
  refine (test_lip f (ok f y ha hb hs z) (ok f y ha hb hs z')).trans ?_
  rw [dist_eq_norm,dist_eq_norm,price,mul_assoc]
  exact mul_le_mul_of_nonneg_left (outer_gap y ha hb hs z z') (sq_nonneg _)

def sensor {B : Ω → ℝ} (hb₀ : ∀ z, B z = pinned y.s σ f (triple y z)) :
    Tangent.Sensor y.fixedG B (fun z => fderiv ℝ (read y.s σ f) (y.fixedG z)) where
  read := read y.s σ f
  actual z := by rw [(terminal_spec y z ha hb).2,read_eq,hb₀]
  smooth := read_smooth f y ha hb hs
  derivative z := ((read_smooth f y ha hb hs z).differentiableAt le_rfl).hasFDerivAt
  bound := by
    refine ⟨1,fun z => ?_⟩
    rw [hb₀]
    exact test_bound f (admissible f y ha hb hs z)
  lip := by
    refine ⟨⟨price y.S σ f, by unfold price;positivity⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
    rintro _ ⟨z,rfl⟩ _ ⟨u,rfl⟩
    exact read_gap f y ha hb hs z u

theorem compressed_identity (z : Ω) (T : Operator) :
    fderiv ℝ (pinned y.s σ f) (triple y z) (0,0,T) =
    fderiv ℝ (read y.s σ f) (y.fixedG z) (Gauge.Shot.MotionData.sandwich (y.fixedG z) T) := by
  let l := fun V : Operator => (principal y.b.ref,y.P,V)
  let L := (0 : Operator →L[ℝ] Operator).prod
    ((0 : Operator →L[ℝ] Operator).prod (ContinuousLinearMap.id ℝ Operator))
  have hl : HasFDerivAt l L (y.b.V z) :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have he : ContDiffAt ℝ 1 (pinned y.s σ f) (l (y.b.V z)) :=
    Scalar.smooth f y ha hb hs z
  have ht := (he.differentiableAt le_rfl).hasFDerivAt.comp (y.b.V z) hl
  let c := reference y ha hb
  have hd : pinned y.s σ f ∘ l = read y.s σ f ∘ green c.a c.L :=
    funext fun V => (read_eq f y.s σ (l V)).symm
  have hg := ((Annular.smooth (c.unit z)).differentiableAt le_rfl).hasFDerivAt
  have hq : HasFDerivAt (read y.s σ f) (fderiv ℝ (read y.s σ f) (y.fixedG z))
      (green c.a c.L (y.b.V z)) := by
    rw [c.val]
    exact ((read_smooth f y ha hb hs z).differentiableAt le_rfl).hasFDerivAt
  have hr := hq.comp (y.b.V z) hg
  rw [← hd] at hr
  have hj := DFunLike.congr_fun (ht.unique hr) T
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,derivative (c.unit z),c.val] at hj
  exact hj

end Critical.Shield.Method.Vary.Lens.Scalar
