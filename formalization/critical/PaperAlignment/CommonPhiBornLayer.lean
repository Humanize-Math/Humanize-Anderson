import PaperAlignment.CommonPhiBornTrial
import PaperAlignment.CommonPhiBornMask

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiBornLayerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Outer

open Born
variable {i : Cutoff} {Q : KineticMatrix} {g T r p : ℝ} (hQ : matrixCube Q (1/8))
local notation "V₀" => bornTrial φ (Seed.copy W 0) i hQ r g

def responseLayer (i : Cutoff) (hQ : matrixCube Q (1/8)) (r g : ℝ) (j : ℕ) (y : ℕ → Ω) :=
  (r:ℂ) • phiInsert a hₐ j (h.mask j (restore W y)) (bornTrial φ (Seed.copy W 0) i hQ r g y)

theorem layer_control (hr : 0 < r) (hi : i.ε * φ.radius < 1 / 2)
    (hu : amplitudeSq i r g ≤ 1) (hp : 0 ≤ p) (hj : j < a.grid.k)
    (hf : ∀ x, (P₀).real (h.fires j x) ≤ p^2) :
    Measurable (h.responseLayer i hQ r g j) ∧
    Stay.Second (P₀) (h.responseLayer i hQ r g j)
      ((r*(q.setup.M/a.startTime))^2*((2+6*Outer.energyPrice φ)*p)) := by
  let F := Phi.operator hₐ (a.grid.pos (j+1)) a.rolling_good.2.1.1
  let Y := fun y => h.firingOp j y (F (V₀ y))
  have hh : Measurable Y ∧ Stay.Second (P₀) Y ((2+6*Outer.energyPrice φ)*p) :=
    phi_trial φ (Seed.copy W 0) i hₐ (a.grid.pos (j+1)) a.rolling_good.2.1.1 g hQ hr hi hu
      (h.firing_small hp j hf) (h.firing_bound j)
  have hc : ‖F.adjoint‖ ≤ 1 := by rw [ContinuousLinearMap.adjoint.norm_map]; exact Phi.contract _ _ _
  have hx := operator_second hh.1 hh.2 hc
  have he : h.responseLayer i hQ r g j =
      fun y => ((r*(q.setup.M/τ):ℝ):ℂ) • F.adjoint (Y y) := by
    funext y
    rw [Complex.ofReal_mul,←smul_smul]
    rfl
  rw [he]
  have hm := second_scale hx (r*(q.setup.M/τ))
  refine ⟨(continuous_const.smul F.adjoint.continuous).measurable.comp hh.1,hm.integrable,
    hm.bound.trans (mul_le_mul_of_nonneg_right ?_ (by unfold Outer.energyPrice; positivity))⟩
  have hs : a.startTime ≤ τ :=
    a.grid.start.symm.trans_le (a.grid.increasing (Nat.zero_le _) hj)
  have ht := a.grid.pos (j+1)
  have hn := q.setup.nonneg
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hn a.startTime_pos hs) hr.le) _

end PhiPlane
end Critical.Shield.Prescribed
