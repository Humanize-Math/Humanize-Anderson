import PaperAlignment.CommonPhiSampled
import Critical.FixedTrackTime

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiCapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix RollingNoise.Six
open scoped ContinuousMap
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j ≤ a.grid.k)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

/-- Both one-sided values at an insertion are retained. The chart
variable is log r, so the positive scale parameter of Exposure is -u. -/
def faceValue (u : a.grid.arc j) :=
  h.exposure hj (s:=-(u:ℝ)) (by rw [neg_neg]; exact u.property)

theorem face_identity (u v : a.grid.arc j) (z : ℕ → Ω) :
    (h.faceValue hj u).resolved z - (h.faceValue hj v).resolved z =
      (h.faceValue hj u).resolved z * (((α₀).L (-v.val) - (α₀).L (-u.val)) *
        (h.faceValue hj v).resolved z) := by
  let U := h.faceValue hj u
  let V := h.faceValue hj v
  let A := U.bare.A z
  let L := (α₀).L (-v.val) - (α₀).L (-u.val)
  ext f : 1
  let y := V.liftR z f
  have he : (α₀).screened (-v.val) A y = f := (V.inverse z).apply_inverse f
  have hh : (α₀).screened (-u.val) A y = f - L (y:UnitTorusL2) := by
    rw [screened_apply] at he
    rw [screened_apply]
    unfold L
    rw [ContinuousLinearMap.sub_apply,← he]
    abel
  have hm := (U.inverse z).inverse_apply y
  change U.resolved z ((α₀).screened (-u.val) A y) = (y:UnitTorusL2) at hm
  rw [hh,map_sub] at hm
  change U.resolved z f - (y:UnitTorusL2) = U.resolved z (L y)
  exact (sub_eq_iff_eq_add).mpr ((sub_eq_iff_eq_add.mp hm).trans (add_comm _ _))

theorem face_integrable (u : a.grid.arc j) :
    Integrable (h.faceValue hj u).resolved (P₀) := by
  have ht := (h.faceValue hj u).strong
    ((h.allowed.phiStrongPre hₐ j).comp_measurable (restore_measurable W))
  exact (integrable_const (time (-u.val)/(δ₀))).mono' ht.aestronglyMeasurable
    (Filter.Eventually.of_forall (h.faceValue hj u).bound)

def faceMean (u : a.grid.arc j) : UnitTorusOperator :=
  ∫ z, (h.faceValue hj u).resolved z ∂(P₀)

theorem face_continuous : Continuous (h.faceMean hj) := by
  refine continuous_iff_continuousAt.mpr fun v => ?_
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let K (u : a.grid.arc j) := time (-u.val)/(δ₀)
  let L (u : a.grid.arc j) := (α₀).L (-u.val)
  have hk : Continuous K := (FixedTrack.time_cont.comp continuous_subtype_val.neg).div_const _
  have hl : Continuous L := (FixedTrack.L_cont _).comp continuous_subtype_val.neg
  have hm : Tendsto (fun u => K u * (‖L v - L u‖ * K v)) (𝓝 v) (𝓝 0) := by
    simpa using ((hk.mul ((continuous_const.sub hl).norm.mul continuous_const)) :
      Continuous (fun u => K u * (‖L v - L u‖ * K v))).tendsto v
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun u => ?_) hm
  rw [faceMean,faceMean,← integral_sub (h.face_integrable hj u) (h.face_integrable hj v)]
  refine (norm_integral_le_of_norm_le_const
    (C := K u * (‖L v-L u‖ * K v)) (.of_forall fun z => ?_)).trans ?_
  swap
  · rw [measureReal_univ_eq_one,mul_one]
  rw [h.face_identity hj u v z]
  exact (norm_mul_le _ _).trans (mul_le_mul ((h.faceValue hj u).bound z)
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ((h.faceValue hj v).bound z)
      (norm_nonneg _))) (norm_nonneg _) ((norm_nonneg _).trans ((h.faceValue hj u).bound z)))

end PhiPlane
end Critical.Shield.Prescribed
