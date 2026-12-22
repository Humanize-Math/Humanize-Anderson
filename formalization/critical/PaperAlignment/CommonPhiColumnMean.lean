import PaperAlignment.CommonPhiDelayedEnergy
import PaperAlignment.CommonPhiCap
import Critical.AnnulusEntry

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiCoupledColumnMeanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

section
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {R : Z → UnitTorusOperator}

theorem energy_mean (t : ℝ) (x D : UnitTorusL2) (hR : Integrable R μ) :
    (∫ z, (energyColumn t x D ∘ R) z ∂μ) =
      energyColumn t x D (∫ z, R z ∂μ) := by
  have he (V : UnitTorusOperator) : energyColumn t x D V =
      t*(Annular.entry D V - (⟪x,D⟫_ℂ).re) := by
    rw [energyColumn,inner_sub_left,Complex.sub_re,← inner_conj_symm (V D) D,Complex.conj_re]
    rfl
  simp only [Function.comp_apply,he]
  have hi := (Annular.entry D).integrable_comp hR
  rw [integral_const_mul,integral_sub hi (integrable_const _),
    integral_const,measureReal_univ_eq_one,one_smul,(Annular.entry D).integral_comp_comm hR]

omit [IsProbabilityMeasure μ] in
theorem size_mean (D : UnitTorusL2) (hR : Integrable (fun z => R z * R z) μ)
    (hs : ∀ z x y, ⟪R z x,y⟫_ℂ = ⟪x,R z y⟫_ℂ) :
    (∫ z, (sizeColumn D ∘ R) z ∂μ) =
      Annular.entry D (∫ z, R z * R z ∂μ) := by
  rw [← (Annular.entry D).integral_comp_comm hR]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change ‖R z D‖^2 = (⟪D,R z (R z D)⟫_ℂ).re
  rw [← hs]
  exact norm_sq_eq_re_inner (𝕜 := ℂ) _

end

def arcEnd (a : Gauge W φ m B n) (j : ℕ) : a.grid.arc j :=
  ⟨a.grid.logPoint (j+1),a.grid.arc_right j⟩

theorem inverseAt_eq :
    h.inverseAt hj = (h.faceValue hj.le (arcEnd a j)).resolved := by
  funext z
  exact ((h.preFace hj).onSource_resolved (W:=W) z).symm

theorem inverseAt_integrable : Integrable (h.inverseAt hj) (P₀) := by
  rw [h.inverseAt_eq]
  exact h.face_integrable hj.le _

def faceSecond (hj : j < a.grid.k) : UnitTorusOperator :=
  ∫ z, h.inverseAt hj z * h.inverseAt hj z ∂(P₀)

theorem faceSecond_integrable :
    Integrable (fun z => h.inverseAt hj z * h.inverseAt hj z) (P₀) := by
  have hm := h.inverseAt_strong hj
  refine (integrable_const (((τ)/(δ₀))^2)).mono' (hm.mul hm).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [sq]
  have hb := h.inverseAt_bound hj z
  exact (norm_mul_le _ _).trans (mul_self_le_mul_self (norm_nonneg _) hb)

theorem energy_face (x D : UnitTorusL2) :
    (∫ z, (energyColumn (τ) x D ∘ h.inverseAt hj) z ∂(P₀)) =
      energyColumn (τ) x D (h.faceMean hj.le (arcEnd a j)) := by
  rw [energy_mean _ _ _ (h.inverseAt_integrable hj),h.inverseAt_eq]
  rfl

theorem size_face (D : UnitTorusL2) :
    (∫ z, (sizeColumn D ∘ h.inverseAt hj) z ∂(P₀)) =
      Annular.entry D (h.faceSecond hj) := by
  refine size_mean D (h.faceSecond_integrable hj) ?_
  intro z x y
  unfold inverseAt
  rw [← h.medium_readout hj]
  exact (h.medium (restore W z) j hj).R_symm _ _

end PhiPlane
end Critical.Shield.Prescribed
