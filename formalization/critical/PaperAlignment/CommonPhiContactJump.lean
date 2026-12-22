import PaperAlignment.CommonPhiInitialIntegral
import PaperAlignment.CommonPhiWalkJump

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiContactJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- The expected scalar can jump only downwards when the positive
insertion is applied, for the actual anisotropic screening operator. -/
theorem cap_insertion :
    h.capValue hj (arcStart a (j+1)) ≤ h.capValue hj.le (arcEnd a j) := by
  let Y := h.faceValue hj.le (arcEnd a j)
  let Z := h.faceValue hj (arcStart a (j+1))
  let s := -a.grid.logPoint (j+1)
  let g := m.rawRule W a.grid (α₀) (⌊n⌋₊:ℝ)
  let hn := a.rolling_good.2.1.1
  let b := h.allowed.base
  have ht := end_time hj
  have hd : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  have he (y : ℕ → Ω) : driftRate (time s) (Z.resolved y) ≤ driftRate (time s) (Y.resolved y) := by
    let V := Phi.change g a.grid hₐ hn b (restore W y) j
    have hh : Added V.U (time s) V.M := by
      unfold s
      rw [ht]
      exact Micro.insertion V (a.grid.pos _) (Phi.correction_bound g a.grid hₐ hn b (restore W y) j)
    have he : Z.bare.V y = Y.bare.V y + V.U := rfl
    have hp : Z.bare.ref.D = Y.bare.ref.D := rfl
    have hx := walk_jump Y y Z hh he hp
    change δ₀*‖fluctuation (time s) (Z.resolved y)-fluctuation (time s) (Y.resolved y)‖^2 ≤
      time s*driftRate (time s) (Y.resolved y) - time s*driftRate (time s) (Z.resolved y) at hx
    exact le_of_mul_le_mul_left (sub_nonneg.mp
      ((mul_nonneg hd.le (sq_nonneg _)).trans hx)) (time_pos _)
  have hz : Integrable Z.resolved (P₀) := h.face_integrable hj _
  have hy : Integrable Y.resolved (P₀) := h.face_integrable hj.le _
  have hi := integral_mono (integrable_drift hz (time s)) (integrable_drift hy (time s)) he
  rw [Micro.drift_mean hz,Micro.drift_mean hy] at hi
  rw [cap_drift_eq,cap_drift_eq]
  exact mul_le_mul_of_nonneg_left hi (time_pos _).le

end PhiPlane
end Critical.Shield.Prescribed
