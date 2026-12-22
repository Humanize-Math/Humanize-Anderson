import PaperAlignment.CommonPhiMoveGraph
import PaperAlignment.CommonPhiZeroVariation

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMoveRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {U : UnitTorusOperator}

def modePrice (t η C : ℝ) (v : UnitTorusDomain) :=
  η*‖(v:UnitTorusL2)‖^2 + C*‖(v:UnitTorusL2)‖*(t*‖bareDomainOperator 1 v‖)

def ModeSlope (U : UnitTorusOperator) (t r η C : ℝ) :=
  ∀ k, ‖channel k k U - channel 0 0 U‖ ≤ r*(η+C*t*massiveFrequency 1 k)

theorem StationaryMean.price {t r η C : ℝ} (hm : StationaryMean U) (ht : 0 < t)
    (hr : 0 < r) (hη : 0 < η) (hC : 0 ≤ C) (hs : ModeSlope U t r η C)
    (v : UnitTorusDomain) :
    Annular.entry v U / r - (channel 0 0 U).re/r * ‖(v:UnitTorusL2)‖^2 ≤
      modePrice t η C v := by
  have hh := hm.entry (mul_pos hr hη) (by positivity : 0 ≤ r*(C*t)) (fun k => by
    simpa only [mul_add,mul_assoc] using hs k) v
  rw [div_mul_eq_mul_div,←sub_div,div_le_iff₀ hr]
  exact hh.trans_eq (by unfold modePrice; ring)

def ModeBounds (hj : j < a.grid.k) (J η C : ℝ) :=
  ModeSlope (h.faceMean hj.le (arcEnd a j)) (τ) (τ) η C ∧
  ModeSlope (h.faceSecond hj) (τ) ((τ)^2) η C ∧
  (channel 0 0 (h.faceSecond hj)).re/((τ)^2) ≤ J+η

theorem second_normalized (v : UnitTorusL2) :
    h.secondValue hj v = Annular.entry v (h.faceSecond hj) / (τ)^2 := by
  let V := h.faceSecond hj
  change (⟪(τ)⁻¹ • v,V ((τ)⁻¹ • v)⟫_ℂ).re = (⟪v,V v⟫_ℂ).re / (τ)^2
  rw [← Complex.coe_smul,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    ← mul_assoc,← sq,inv_pow,div_eq_mul_inv,mul_comm]

variable [StandardBorelSpace Ω]
theorem mode_entry (hm : MovingProbes m) {η C : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C) (hs : h.ModeBounds hj J η C) (v : UnitTorusDomain) :
    h.faceOscillation hj v ≤ modePrice (τ) η C v ∧
    h.secondValue hj v ≤ (J+η)*‖(v:UnitTorusL2)‖^2 + modePrice (τ) η C v := by
  obtain ⟨hp,hq⟩ := h.stationary_moments hj hm
  have ht := a.grid.pos (j+1)
  refine ⟨hp.price ht ht hη hC hs.1 v,?_⟩
  have hh := hq.price ht (pow_pos ht 2) hη hC hs.2.1 v
  rw [h.second_normalized]
  exact (sub_le_iff_le_add'.mp hh).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right hs.2.2 (sq_nonneg _)) _)

end PhiPlane
end Critical.Shield.Prescribed
