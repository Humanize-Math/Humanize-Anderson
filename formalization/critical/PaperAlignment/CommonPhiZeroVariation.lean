import PaperAlignment.CommonPhiZeroCap

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiZeroVariationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {p : ℕ} {η C : ℝ}

def firstVariation (hj : j < a.grid.k) (v : UnitTorusL2) (z : ℕ → Ω) :=
  Annular.entry v (h.inverseAt hj z - h.faceMean hj.le (arcEnd a j)) / (τ)

def secondVariation (hj : j < a.grid.k) (v : UnitTorusL2) (z : ℕ → Ω) :=
  Annular.entry ((τ)⁻¹ • v) (h.inverseAt hj z * h.inverseAt hj z - h.faceSecond hj)

theorem first_error_eq (v : UnitTorusL2) (z : ℕ → Ω) :
    rawDrift (τ) v (h.inverseAt hj z) - h.firstValue hj v = h.firstVariation hj v z := by
  rw [firstVariation,map_sub,sub_div,rawDrift_eq,firstValue,sub_sub_sub_cancel_right]

theorem second_error_eq (v : UnitTorusL2) (z : ℕ → Ω) :
    sizeColumn ((τ)⁻¹ • v) (h.inverseAt hj z) - h.secondValue hj v =
      h.secondVariation hj v z := by
  rw [secondVariation,map_sub,secondValue]
  congr 1
  let y := (τ)⁻¹ • v
  let V := h.inverseAt hj z
  have he (f g : UnitTorusL2) : ⟪V f,g⟫_ℂ = ⟪f,V g⟫_ℂ := by
    unfold V inverseAt
    rw [← h.medium_readout hj]
    exact (h.medium (restore W z) j hj).R_symm _ _
  change ‖V y‖^2 = (⟪y,V (V y)⟫_ℂ).re
  rw [← he]
  exact norm_sq_eq_re_inner (𝕜 := ℂ) _

/-- Only the spatial oscillation of the expected first operator,
the second operator, and the two centered matrix elements. -/
def SpectralBounds (hj : j < a.grid.k) (v : UnitTorusL2) (p : ℕ) (C η : ℝ) : Prop :=
  let S := restore W ⁻¹' h.safe j
  h.faceOscillation hj v ≤ η ∧ h.secondValue hj v ≤ C+η ∧
  eLpNorm (h.firstVariation hj v) p ((P₀).restrict S) ≤ ENNReal.ofReal η ∧
  eLpNorm (h.secondVariation hj v) p ((P₀).restrict S) ≤ ENNReal.ofReal η

theorem raw_spectral {v : UnitTorusL2} (hη : 0 ≤ η)
    (h₁ : h.firstValue hj v ≤ h.faceOscillation hj v + η/2)
    (h₂ : h.SpectralBounds hj v p C (η/2)) :
    h.RawBounds hj v p C η := by
  obtain ⟨he,hg,ha,hb⟩ := h₂
  have he' := ENNReal.ofReal_le_ofReal (half_le_self hη)
  unfold RawBounds
  simp_rw [h.first_error_eq,h.second_error_eq]
  exact ⟨by linarith only [h₁,he],hg.trans (add_le_add_left (half_le_self hη) _),
    ha.trans he',hb.trans he'⟩

end PhiPlane
end Critical.Shield.Prescribed
