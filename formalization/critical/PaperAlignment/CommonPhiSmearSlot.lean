import PaperAlignment.CommonPhiScatterIdentity

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiSmearSlotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "c₀" => cutoffGreenSymbol (a.grid.t (j+1)) 1

local notation "f₀" => Mass.unitVector
variable {k' : Grid 4}

theorem response_full (k : Grid 4) (y : ℕ → Ω) :
    h.responseSlot hj k y =
      (cutoffGreenSymbol (τ) ((α₀).ω k) * (c₀))⁻¹ •
        channel k 0 (h.inverseAt hj y - (α₀).shortGreen (-(arcEnd a j).val)) := by
  let s := -(arcEnd a j).val
  have ht : time s = (τ) := end_time hj
  rw [h.inverseAt_eq]
  change normalizer hₐ s k 0 • channel k 0
    ((h.faceValue hj.le (arcEnd a j)).resolved y - (α₀).shortGreen s) = _
  rw [normalizer,ht,slot_reference_zero]

theorem response_full_coef (k : Grid 4) (y : ℕ → Ω) :
    (torusOperatorFourierBasis 1).repr (fluctuation (τ) (h.inverseAt hj y)) k =
      (cutoffGreenSymbol (τ) ((α₀).ω k):ℂ) * h.responseSlot hj k y := by
  have ht := a.grid.pos (j+1)
  have hc := cutoffGreenSymbol_pos ht ((α₀).pos k)
  have hc₀ := cutoffGreenSymbol_pos ht zero_lt_one
  have he : fluctuation (τ) (h.inverseAt hj y) =
      (((c₀)⁻¹:ℝ):ℂ) • ((h.inverseAt hj y -
        (α₀).shortGreen (-(arcEnd a j).val)) (torusOperatorMode 1 0)) := by
    rw [ContinuousLinearMap.sub_apply,shortGreen_mode,show time (-(arcEnd a j).val) = (τ) from end_time hj,slot_reference_zero,
      smul_sub,smul_smul,←Complex.ofReal_mul,inv_mul_cancel₀ hc₀.ne',Complex.ofReal_one,one_smul]
    rfl
  rw [he,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,response_full _ _ k,
    Gauge.Shot.channel_apply,Complex.real_smul,←mul_assoc,←Complex.ofReal_mul,
    mul_inv_rev,mul_left_comm,mul_inv_cancel₀ hc.ne',mul_one]

theorem response_slot_int (k : Grid 4) :
    Integrable (h.responseSlot hj k) (P₀) := by
  rw [funext (h.response_full hj k)]
  exact ((channel k 0).integrable_comp ((h.inverseAt_integrable hj).sub
    (integrable_const _))).smul _

end PhiPlane
end Critical.Shield.Prescribed
