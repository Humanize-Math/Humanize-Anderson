import PaperAlignment.CommonPhiPrefixFace
import PaperAlignment.CommonPhiPathGrowth

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLocalMaskFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance commonPhiLocalMaskMeasure : MeasurableSpace C(UnitTorus,ℝ) := borel _
local instance commonPhiLocalMaskBorel : BorelSpace C(UnitTorus,ℝ) := ⟨rfl⟩

def fires (j : ℕ) (x : UnitTorus) := {y : ℕ → Ω | h.mask j (restore W y) x ≠ 0}

theorem mask_sample (j : ℕ) : Measurable (fun y => h.mask j (restore W y)) :=
  ((m.rawRule W a.grid (α₀) ⌊n⌋₊).meas j (h.stage j)).comp (restore_measurable W)

theorem mask_range (j : ℕ) (y : ℕ → Ω) (x : UnitTorus) :
    h.mask j (restore W y) x ∈ Icc (0:ℝ) 1 :=
  (m.rawRule W a.grid (α₀) ⌊n⌋₊).range j (h.stage j) _ x

theorem mask_integrable (j : ℕ) : Integrable (fun y => h.mask j (restore W y)) (P₀) := by
  refine (integrable_const (1:ℝ)).mono' (h.mask_sample j).aestronglyMeasurable
    (.of_forall fun y => ?_)
  refine (ContinuousMap.norm_le _ zero_le_one).mpr (fun x => ?_)
  rw [Real.norm_of_nonneg (h.mask_range j y x).1]
  exact (h.mask_range j y x).2

theorem mask_mean (j : ℕ) (x : UnitTorus) :
    |(∫ y, h.mask j (restore W y) ∂(P₀)) x| ≤ (P₀).real (h.fires j x) := by
  have hm : MeasurableSet (h.fires j x) := by
    exact (measurableSet_eq_fun ((ContinuousMap.evalCLM ℝ x).continuous.measurable.comp
      (h.mask_sample j)) (show Measurable (fun _ : ℕ → Ω => (0:ℝ)) from measurable_const)).compl
  have hi := h.mask_integrable j
  change |ContinuousMap.evalCLM ℝ x (∫ y, h.mask j (restore W y) ∂(P₀))| ≤ _
  rw [←(ContinuousMap.evalCLM ℝ x).integral_comp_comm hi,←Real.norm_eq_abs]
  have hc := (integrable_const (μ:=(P₀)) (1:ℝ)).indicator hm
  refine (norm_integral_le_of_norm_le hc (.of_forall fun y => ?_)).trans_eq ?_
  · change ‖h.mask j (restore W y) x‖ ≤ _
    by_cases hy : y ∈ h.fires j x
    · rw [indicator_of_mem hy,Real.norm_of_nonneg (h.mask_range j y x).1]
      exact (h.mask_range j y x).2
    rw [indicator_of_not_mem hy,show h.mask j (restore W y) x = 0 from not_ne_iff.mp hy,norm_zero]
  · rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]

end PhiPlane
end Critical.Shield.Prescribed
