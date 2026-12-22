import PaperAlignment.CommonPhiColumnMean
import Critical.AlarmMaskDiagonal

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiColumnShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def rawDrift (t : ℝ) (u : UnitTorusL2) (R : UnitTorusOperator) :=
  ⟪R (t⁻¹ • u)-u,u⟫_ℝ

def arrivalPrice (α δ : ℝ) :=
  (Medium.ceiling α δ+1)*(4+α) + ((4+α)/δ+α) +
    (Medium.ceiling α δ+δ⁻¹)*((4+α)/δ)

theorem arrivalPrice_nonneg {δ : ℝ} (ha : 0 < α) (hd : 0 < δ) :
    0 ≤ arrivalPrice α δ := by
  unfold arrivalPrice
  have := Medium.ceiling_nonneg ha hd
  positivity

private theorem drift_pair {t α δ : ℝ} {a : RealAxis.HeatSymbol} {b : Kinetic}
    {G : KineticMatrix} (p : Medium a b t δ) (hg : matrixCube G (1/8))
    (hc : b.D = (matrixHeat G hg).D) (hd : 0 < δ) (ha : 0 < α) (ht : t ≤ 1)
    (u : UnitTorusDomain) :
    let v := (u:UnitTorusL2)
    let y := terminalSmoothing α t ha.le p.step.pos v
    |t*(⟪y,p.effective y⟫_ℂ).re - rawDrift t v p.step.R| +
      |‖p.state y‖^2 - sizeColumn (t⁻¹ • v) p.step.R| ≤
      arrivalPrice α δ * ‖v‖ * (t*‖bareDomainOperator 1 u‖) := by
  intro v y
  let X := p.state y
  let Z := p.step.R (t⁻¹ • v)
  let N := t * ‖bareDomainOperator 1 u‖
  have ht' := p.step.pos
  have hy : ‖y‖ ≤ ‖v‖ := ((terminalSmoothing α t ha.le ht').le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (torusFourierMultiplier_norm_le _ _ _))
  have hX : ‖X‖ ≤ Medium.ceiling α δ * ‖v‖ := p.test_uniform hg hc hd ha ht v
  have hZ : ‖Z‖ ≤ δ⁻¹*‖v‖ := by
    refine (p.step.R.le_of_opNorm_le (p.R_norm hd) _).trans_eq ?_
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht'.le)]
    field_simp
    ring
  have hxz : ‖X-Z‖ ≤ (4+α)/δ*N := p.test_approx hg hc hd ha.le u
  have hyv : ‖y-v‖ ≤ α*N := (smooth_loss ha.le ht' u).trans_eq (mul_assoc _ _ _)
  have he : |t*(⟪y,p.effective y⟫_ℂ).re - ⟪X-y,v⟫_ℝ| ≤
      (Medium.ceiling α δ*‖v‖+‖v‖)*((4+α)*N) := by
    rw [abs_sub_comm,←Real.norm_eq_abs]
    refine (p.displacement ha.le hg hc y u).trans ?_
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hX hy))
      (by positivity)
  have hw : |⟪X-y,v⟫_ℝ - rawDrift t v p.step.R| ≤
      ((4+α)/δ*N + α*N)*‖v‖ := by
    change |⟪X-y,v⟫_ℝ - ⟪Z-v,v⟫_ℝ| ≤ _
    rw [← inner_sub_left, ← Real.norm_eq_abs]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add hxz hyv)
  have hs : |‖X‖^2 - ‖Z‖^2| ≤ (Medium.ceiling α δ*‖v‖+δ⁻¹*‖v‖)*((4+α)/δ*N) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (add_le_add hX hZ) ((abs_norm_sub_norm_le _ _).trans hxz)
      (abs_nonneg _) (add_nonneg ((norm_nonneg _).trans hX) ((norm_nonneg _).trans hZ))
  refine (add_le_add ((abs_sub_le _ _ _).trans (add_le_add he hw)) hs).trans_eq ?_
  unfold arrivalPrice N
  ring

theorem drift_column {t α δ : ℝ} {a : RealAxis.HeatSymbol} {b : Kinetic}
    {G : KineticMatrix} (p : Medium a b t δ) (hg : matrixCube G (1/8))
    (hc : b.D = (matrixHeat G hg).D) (hd : 0 < δ) (ha : 0 < α) (ht : t ≤ 1)
    (u y : UnitTorusDomain) (hy : (y:UnitTorusL2) = terminalSmoothing α t ha.le p.step.pos u) :
    let v := (u:UnitTorusL2)
    let D := Alarm.diagonal a b t y
    |energyColumn t y D p.step.R - rawDrift t v p.step.R| +
      |sizeColumn D p.step.R - sizeColumn (t⁻¹ • v) p.step.R| ≤
      arrivalPrice α δ * ‖v‖ * (t*‖bareDomainOperator 1 u‖) := by
  have hh := drift_pair p hg hc hd ha ht u
  dsimp only at hh
  rw [← hy,p.formula,p.solve] at hh
  exact hh

end PhiPlane
end Critical.Shield.Prescribed
