import PaperAlignment.CommonPhiInitialCorrection
import PaperAlignment.CommonPhiLowFace

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiInitialIntegralFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

open Gauge.Shot (channel)
variable {κ C η : ℝ}



open Micro
local notation "f₀" => Mass.unitVector

theorem cap_drift_eq {i : ℕ} (hi : i ≤ a.grid.k) (u : a.grid.arc i) :
    h.capValue hi u = time (-u.val)*driftRate (time (-u.val)) (h.faceMean hi u) := by
  have he : (matrixHeat Gₐ hₐ).ω 0 = 1 := by
    simp [matrixHeat,matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  rw [capValue,map_sub,Complex.smul_re,Complex.sub_re,smul_eq_mul,cap_free,
    normalizer,he,driftRate,sq,div_eq_mul_inv,mul_comm (readMode _ - _)]
  rfl

def bareSize (j : ℕ) :=
  ∫ y, ‖h.phase j (restore W y) f₀‖^2 ∂(P₀)

theorem bare_size_int {i : ℕ} (hi : i ≤ a.grid.k) :
    Integrable (fun y => ‖h.phase i (restore W y) f₀‖^2) (P₀) := by
  have hc : Continuous (fun T : UnitTorusOperator => ‖T f₀‖^2) := by fun_prop
  refine (integrable_const ((q.setup.potential/a.startTime)^2)).mono'
    (hc.comp_aestronglyMeasurable (h.bare_integrable hi).aestronglyMeasurable)
    (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have he := (h.phase i (restore W y)).le_of_opNorm_le
    (h.allowed.phiBounded hₐ hi (restore W y)) f₀
  rw [unit_norm,mul_one] at he
  exact pow_le_pow_left₀ (norm_nonneg _) he 2

theorem cap_linear {i : ℕ} (hi : i ≤ a.grid.k) (u : a.grid.arc i) :
    let t := time (-u.val)
    |h.capValue hi u + t*h.barePrice i| ≤ t*(t/(δ₀)*h.bareSize i) := by
  intro t
  let R := (h.faceValue hi u).resolved
  let V y := h.phase i (restore W y)
  have hr : Integrable R (P₀) := h.face_integrable hi u
  have hv : Integrable V (P₀) := h.bare_integrable hi
  rw [cap_drift_eq,←mul_add,abs_mul,abs_of_pos (time_pos _)]
  apply mul_le_mul_of_nonneg_left _ (time_pos _).le
  change |driftRate t (∫ y, R y ∂(P₀)) + readMode (∫ y, V y ∂(P₀))| ≤ _
  rw [←Micro.drift_mean hr,←readMode.integral_comp_comm hv,←integral_add (integrable_drift hr t)
    (readMode.integrable_comp hv),←Real.norm_eq_abs,bareSize,←integral_const_mul]
  refine norm_integral_le_of_norm_le ((h.bare_size_int hi).const_mul _) (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨hG,hs⟩ := h.allowed.phiSymbol hₐ i
  exact drift_estimate (h.faceValue hi u) y hG hs

end PhiPlane
end Critical.Shield.Prescribed
