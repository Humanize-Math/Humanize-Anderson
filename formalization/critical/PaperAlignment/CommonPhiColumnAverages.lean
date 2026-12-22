import PaperAlignment.CommonPhiColumnShift
import PaperAlignment.CommonPhiDelayedMoment

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiColumnAveragesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem rawDrift_eq (t : ℝ) (v : UnitTorusL2) (R : UnitTorusOperator) :
    rawDrift t v R = Annular.entry v R / t - ‖v‖^2 := by
  rw [rawDrift,inner_sub_left, real_inner_self_eq_norm_sq,real_inner_comm,
    ← Complex.coe_smul,map_smul,Complex.coe_smul,real_inner_smul_right,
    real_pair,div_eq_mul_inv,mul_comm]
  rfl

theorem drift_measurable (v : UnitTorusL2) :
    Measurable (rawDrift (τ) v ∘ h.inverseAt hj) := by
  have hc : Continuous (rawDrift (τ) v) := by
    change Continuous (fun R => rawDrift (τ) v R)
    simp_rw [rawDrift_eq]
    exact ((Annular.entry v).continuous.div_const _).sub continuous_const
  exact (hc.comp_stronglyMeasurable (h.inverseAt_strong hj)).measurable

def firstValue (hj : j < a.grid.k) (v : UnitTorusL2) :=
  Annular.entry v (h.faceMean hj.le (arcEnd a j)) / (τ) - ‖v‖^2

def secondValue (hj : j < a.grid.k) (v : UnitTorusL2) :=
  Annular.entry ((τ)⁻¹ • v) (h.faceSecond hj)

theorem drift_mean (v : UnitTorusL2) :
    (∫ z, (rawDrift (τ) v ∘ h.inverseAt hj) z ∂(P₀)) = h.firstValue hj v := by
  simp only [Function.comp_apply,rawDrift_eq]
  have hi := h.inverseAt_integrable hj
  rw [integral_sub (((Annular.entry v).integrable_comp hi).div_const _) (integrable_const _),
    integral_const,measureReal_univ_eq_one,one_smul,integral_div,
    (Annular.entry v).integral_comp_comm hi,h.inverseAt_eq]
  rfl

/-- All four quantities use one fixed vector v. The two means are
computed from the actual first and second moments of the operator. -/
def RawBounds (hj : j < a.grid.k) (v : UnitTorusL2) (p : ℕ) (C η : ℝ) : Prop :=
  let S := restore W ⁻¹' h.safe j
  h.firstValue hj v ≤ η ∧ h.secondValue hj v ≤ C+η ∧
  eLpNorm (fun z => rawDrift (τ) v (h.inverseAt hj z) - h.firstValue hj v)
    p ((P₀).restrict S) ≤ ENNReal.ofReal η ∧
  eLpNorm (fun z => sizeColumn ((τ)⁻¹ • v) (h.inverseAt hj z) - h.secondValue hj v)
    p ((P₀).restrict S) ≤ ENNReal.ofReal η

theorem raw_bounds {p : ℕ} {v : UnitTorusL2} {C η : ℝ} (hb : h.RawBounds hj v p C η) :
    let S := restore W ⁻¹' h.safe j
    CenteredSmall (P₀) S (rawDrift (τ) v ∘ h.inverseAt hj) p 0 η ∧
    CenteredSmall (P₀) S (sizeColumn ((τ)⁻¹ • v) ∘ h.inverseAt hj) p C η := by
  intro S
  unfold CenteredSmall
  rw [h.drift_mean hj,h.size_face hj,zero_add]
  exact ⟨⟨hb.1,hb.2.2.1⟩,hb.2.1,hb.2.2.2⟩

end PhiPlane
end Critical.Shield.Prescribed
