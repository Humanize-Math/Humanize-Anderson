import Critical.TangentThermalEnergyLine
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalSilentBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

open scoped ComplexConjugate
local notation "ν" => (volume : Measure UnitTorus)
variable {x x' : UnitTorus}
local notation "Dᵣ" => UnitTorusDomain

private theorem silent_polynomial (k : ℕ) (D : ℝ) :
    ∀ᶠ A : ℝ in atTop, D*A^k ≤ 1/8*Real.exp (1/8000*A) := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) (1/8000) (by norm_num)).const_mul D
  rw [mul_zero] at he
  filter_upwards [eventually_ge_atTop (1:ℝ),
    he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with A ha he
  rw [Real.rpow_natCast,neg_mul,Real.exp_neg,← mul_assoc,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)] at he
  exact he

def silentSize (A : ℝ) := Real.exp (1/16000*A)

theorem silent_local (q : Plan β) (k : ℕ) :
    ∀ᶠ A in atTop, ∀ {l : ℕ} {S H : ℝ}, (l:ℝ) ≤ q.setup.loss.K*A →
      0 < S → 0 ≤ H →
      linePrice q l (silentSize A) (silentSize A)/S^3*(A^k*H)
        ≤ Real.exp (A/4000)*H/S^3/8 := by
  let D := 8+q.setup.loss.K*(heatConst/β)*q.setup.M
  filter_upwards [silent_polynomial (k+1) D,eventually_ge_atTop (1:ℝ)] with A hh ha l S H hl hs hH
  let E := silentSize A
  have hn := q.beta
  have hm := q.setup.nonneg
  have hb := heat_const_nonneg
  have he : 1 ≤ E := Real.one_le_exp_iff.mpr (by linarith)
  have he' : linePrice q l E E ≤ D*A*E^2 := by
    have hu : 8*E ≤ 8*A*E^2 := by
      refine (mul_le_mul_of_nonneg_left (show E ≤ E^2 by nlinarith)
        (by norm_num : (0:ℝ) ≤ 8)).trans ?_
      gcongr
      linarith
    have ht := mul_le_mul_of_nonneg_right hl
      (show 0 ≤ heatConst/β*q.setup.M*E^2 by positivity)
    unfold D linePrice
    linarith only [hu,ht]
  calc
    _ ≤ D*A*E^2/S^3*(A^k*H) := by gcongr
    _ = D*A^(k+1)*E^2*H/S^3 := by rw [pow_succ];ring
    _ ≤ 1/8*Real.exp (1/8000*A)*E^2*H/S^3 := by gcongr
    _ = _ := by
      unfold E silentSize
      rw [←Real.exp_nat_mul,mul_assoc (1/8:ℝ),←Real.exp_add]
      norm_num
      ring_nf


theorem silent_costs (q : Plan β) (k : ℕ) {γ : ℝ} (hγ : 0 < γ) (c d : ℝ) :
    ∀ᶠ A in atTop, ∀ {l : ℕ} {S H : ℝ}, (l:ℝ) ≤ q.setup.loss.K*A →
      0 < S → S ≤ 1 → 0 ≤ H →
      linePrice q l (silentSize A) (silentSize A)/S^3*(A^k*H) +
        3*gateError A γ * (2*(Real.exp (c*A)*H) + Real.exp (d*A)*(A^k*H)) +
        Real.exp A^14*(2*(Real.exp (c*A)*H)*Real.exp (-(7*((|c|+16)*A)))) ≤
        Real.exp (A/4000)*H/S^3/2 := by
  filter_upwards [silent_local q k,silent_polynomial k 1,eventually_ge_atTop ((14+c)/γ),
    eventually_ge_atTop ((15+d)/γ),eventually_ge_atTop (128000:ℝ)]
    with A hs he hc hd ha l S H hl hS h₁ hH
  have hn : 0 ≤ A := by linarith
  have h₂ : gateError A γ * Real.exp (c*A) ≤ 1 := by
    rw [gateError,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_one_iff]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp hc) hn]
  have h₃ : gateError A γ * Real.exp (d*A)*A^k ≤ 1 := by
    have hu : A^k ≤ Real.exp A := by
      rw [one_mul] at he
      refine he.trans ((mul_le_of_le_one_left (Real.exp_pos _).le (by norm_num)).trans ?_)
      exact Real.exp_le_exp.mpr (by linarith)
    refine (mul_le_mul_of_nonneg_left hu
      (mul_nonneg (gateError_nonneg _ _) (Real.exp_pos _).le)).trans ?_
    rw [gateError,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,←Real.exp_add,Real.exp_le_one_iff]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp hd) hn]
  have h₄ : Real.exp A^14*Real.exp (c*A)*Real.exp (-(7*((|c|+16)*A))) ≤ 1 := by
    rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_one_iff]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self c) hn,
      mul_nonneg (abs_nonneg c) hn,hn]
  have hu : 32 ≤ Real.exp (A/4000) := by linarith only [Real.add_one_le_exp (A/4000),ha]
  have hv := (mul_le_mul_of_nonneg_right hu hH).trans (le_div_self
    (by positivity : 0 ≤ Real.exp (A/4000)*H) (by positivity) (pow_le_one₀ hS.le h₁ (n:=3)))
  linarith only [hv,hs hl hS hH,mul_le_mul_of_nonneg_right h₂ hH,
    mul_le_mul_of_nonneg_right h₃ hH,mul_le_mul_of_nonneg_right h₄ hH,hH]

end Board
end Gauge
end Critical.Shield.Method.Vary
