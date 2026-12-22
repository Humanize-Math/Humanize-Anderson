import PaperAlignment.CommonPhiMicroEvaluate
import PaperAlignment.CommonPhiMicroScale

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMicroFaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def arcStart (a : Gauge W φ m B n) (j : ℕ) : a.grid.arc j :=
  ⟨a.grid.logPoint j,a.grid.arc_left j⟩

def barePrice (j : ℕ) :=
  readMode (∫ y, h.phase j (restore W y) ∂(P₀))

theorem bare_integrable (hj' : j ≤ a.grid.k) :
    Integrable (fun y => h.phase j (restore W y)) (P₀) := by
  have hm := (h.allowed.phiStrongPre hₐ j).comp_measurable (restore_measurable W)
  exact (integrable_const (q.setup.potential / a.startTime)).mono' hm.aestronglyMeasurable
    (.of_forall fun y => h.allowed.phiBounded hₐ hj' (restore W y))

include hₐ in
theorem cap_free (s : ℝ) :
    (channel 0 0 ((α₀).shortGreen s)).re = cutoffGreenSymbol (time s) 1 := by
  have he : (matrixHeat Gₐ hₐ).ω 0 = 1 := by
    simp [matrixHeat,matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  rw [Gauge.Shot.channel_apply,shortGreen_mode,he,inner_smul_right,
    inner_self_eq_norm_sq_to_K,(torusOperatorMode_orthonormal 1).norm_eq_one]
  simp

theorem cap_free_bound {i : ℕ} (hi : i ≤ a.grid.k) (u : a.grid.arc i)
    {t A : ℝ} (ht : time (-u.val) = t) (ha : |h.capValue hi u| ≤ A) :
    |t*(readMode (h.faceMean hi u)-cutoffGreenSymbol t 1)| ≤ (cutoffGreenSymbol t 1)^2*A := by
  have he : (matrixHeat Gₐ hₐ).ω 0 = 1 := by
    simp [matrixHeat,matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  have hp := (time_pos _).trans_eq ht
  apply cap_scale hp (cutoffGreenSymbol_pos hp zero_lt_one)
  rw [capValue,map_sub,Complex.smul_re,Complex.sub_re,smul_eq_mul,cap_free,
    normalizer,he,ht] at ha
  exact ha

include hj in
theorem end_time : time (-a.grid.logPoint (j+1)) = (τ) := by
  rw [a.grid.logPoint_time,min_eq_left hj]

end PhiPlane
end Critical.Shield.Prescribed
