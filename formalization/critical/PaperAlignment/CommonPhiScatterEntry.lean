import PaperAlignment.CommonPhiScatterBand
import PaperAlignment.CommonPhiMoveDiagonal
import PaperAlignment.CommonPhiLowFace
import PaperAlignment.CommonPhiMoveMean

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiScatterEntryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def responseSlot (hj : j < a.grid.k) (k : Grid 4) :=
  (h.slots hj.le (s:=-(arcEnd a j).val) (by rw [neg_neg]; exact (arcEnd a j).property) 0).sample k 0

def responseVariance (hj : j < a.grid.k) (k : Grid 4) :=
  ∫ y, ‖h.responseSlot hj k y - ∫ z, h.responseSlot hj k z ∂(P₀)‖^2 ∂(P₀)

theorem slot_reference_zero (hₐ : matrixCube Gₐ (1/8)) : (matrixHeat Gₐ hₐ).ω 0 = 1 := by
  simp [matrixHeat,matrixSymbol,matrixForm,periodicFrequency]

theorem slot_off_green (k : Grid 4) (hk : k ≠ 0) (s : ℝ) :
    channel k 0 ((α₀).shortGreen s) = 0 := by
  rw [Gauge.Shot.channel_apply,shortGreen_mode,inner_smul_right,
    (torusOperatorMode_orthonormal 1).inner_eq_zero hk,mul_zero]

theorem response_off (hk : k' ≠ 0) (y : ℕ → Ω) :
    h.responseSlot hj k' y =
      (cutoffGreenSymbol (τ) ((α₀).ω k') * (c₀))⁻¹ • channel k' 0 (h.inverseAt hj y) := by
  let s := -(arcEnd a j).val
  have ht : time s = (τ) := end_time hj
  rw [h.inverseAt_eq]
  change normalizer hₐ s k' 0 • channel k' 0
    ((h.faceValue hj.le (arcEnd a j)).resolved y - (α₀).shortGreen s) = _
  rw [map_sub,slot_off_green k' hk,sub_zero,normalizer,ht,slot_reference_zero]

theorem response_coef (hk : k' ≠ 0) (y : ℕ → Ω) :
    (torusOperatorFourierBasis 1).repr (fluctuation (τ) (h.inverseAt hj y)) k' =
      (cutoffGreenSymbol (τ) ((α₀).ω k'):ℂ) * h.responseSlot hj k' y := by
  have ht := a.grid.pos (j+1)
  have hc := cutoffGreenSymbol_pos ht ((α₀).pos k')
  have he : (torusOperatorFourierBasis 1).repr f₀ k' = 0 := by
    rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
    exact (torusOperatorMode_orthonormal 1).inner_eq_zero hk
  rw [fluctuation,map_sub,lp.coeFn_sub,Pi.sub_apply,he,sub_zero,
    map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,response_off _ _ hk,
    Gauge.Shot.channel_apply,Complex.real_smul,←mul_assoc,←Complex.ofReal_mul,
    mul_inv_rev,mul_left_comm,mul_inv_cancel₀ hc.ne',mul_one]

variable [StandardBorelSpace Ω]
theorem response_centered (hm : MovingProbes m) (hk : k' ≠ 0) :
    (∫ y, h.responseSlot hj k' y ∂(P₀)) = 0 := by
  have hr : StationaryMean (h.faceMean hj.le (arcEnd a j)) := h.mean_shift hj hm
  simp_rw [h.response_off hj hk]
  rw [integral_smul,(channel k' 0).integral_comp_comm (h.inverseAt_integrable hj),
    h.inverseAt_eq]
  rw [show (∫ z, (h.faceValue hj.le (arcEnd a j)).resolved z ∂(P₀)) =
    h.faceMean hj.le (arcEnd a j) from rfl,hr.off_diagonal hk,smul_zero]

end PhiPlane
end Critical.Shield.Prescribed
