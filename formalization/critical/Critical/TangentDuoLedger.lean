import Critical.TangentDuoRate
import Critical.SpatialRestartMacroExact

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoLedgerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance duoLedgerSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoLedgerBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)



open Shot
local notation "Z₀" => (ℕ → Ω)
variable {X : Column} {μ : Measure (ℕ → Ω)}


local notation "head₁" => s.grid.firstFace y
local notation "r₁" => A^(θ/2:ℝ)


local notation "η₁" => (1/100000000 : ℝ)
local notation "past" => (t-32*Real.log A)

theorem terminal_log : ∀ᶠ A : ℝ in atTop, 100*Real.log A ≤ A := by
  have he := (isLittleO_log_rpow_atTop
    (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.eventually
      (ge_mem_nhds (show (0:ℝ) < 1/100 by norm_num))
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with A he ha
  rw [Real.rpow_one,div_le_iff₀ ha] at he
  linarith only [he]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminal_time (h : s.Room w) (r : s.Shot (past))
    (hA : 2 ≤ A) : let S := (h.contact r.bound r.arc).S
    A^32*Real.exp (past) ≤ Real.exp t ∧
    4*S ≤ Real.exp t^2 ∧ Real.exp t^2/S ≤ A^64 := by
  intro S
  have ha := s.pos
  have hs : S = Real.exp (past)^2 := by
    change RealAxis.HeatSymbol.time (-(past)) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
  have he : Real.exp t = A^32*Real.exp (past) := by
    rw [Real.exp_sub,show (32:ℝ) = ((32:ℕ):ℝ) by norm_num,
      Real.exp_nat_mul,Real.exp_log ha]
    field_simp
  have ht := Real.exp_pos (past)
  have hg : 4 ≤ (A^32)^2 := by
    have hu : 2 ≤ A^32 := hA.trans (le_self_pow₀ (by linarith only [hA]) (by decide : (32:ℕ) ≠ 0))
    nlinarith only [hu]
  refine ⟨he.ge,?_,?_⟩
  · rw [hs,he,mul_pow]
    exact mul_le_mul_of_nonneg_right hg (sq_nonneg _)
  rw [hs,he,mul_pow,mul_div_cancel_right₀ _ (by positivity),←pow_mul]

theorem terminal_budget (a₀ : LensCharges q) (c : ℝ) :
    ∀ᶠ N in atTop, ∀ {A H S t R Y ρ F : ℝ}, 1 ≤ N → N ≤ A → A ≤ 2*N →
      0 ≤ H → 0 < S → Real.exp t ≤ 1 → S ≤ (Real.exp t)^2 →
      S⁻¹ ≤ Real.exp A^6 → (Real.exp t)^2/S ≤ A^64 → 0 ≤ Y →
      Y ≤ Real.exp (a₀.κ/12000*N^((η₁)/2))*H →
      1 ≤ F → ρ ≤ a₀.κ/6000 → Cubic.Warm.zone N F (η₁) (radiusTime t) ≤ R →
      transferCost a₀ A c H S t Y R ≤
        Cubic.Warm.reach N*H/(radiusTime t)^3/4*Cubic.Warm.loss N ρ F (radiusTime t) R/8 := by
  filter_upwards [transfer_budget a₀ (θ:=(η₁)) (by norm_num) 64 c]
    with N hc A H S t R Y ρ F hn hl hu hH hS ht hSt hi hS' hY hy hF hρ hz
  have hn' := zero_lt_one.trans_le hn
  have hh := hc hn hl hu (g:=1) (by rw [one_mul]; exact hn.trans hl) hH hS ht hSt hi hS' hY hy hF hρ hz
  refine hh.trans ?_
  have hi' : insertionRate N ≤ Cubic.Warm.reach N := by
    unfold insertionRate Cubic.Warm.reach
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ hn)).trans (Real.one_le_rpow hn (by norm_num))
  have hL : 0 ≤ Cubic.Warm.loss N ρ F (radiusTime t) R := by unfold Cubic.Warm.loss; positivity
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hL) (by norm_num)
  rw [one_pow,mul_one]
  have hb : 0 ≤ Cubic.Warm.reach N := by unfold Cubic.Warm.reach; positivity
  have hp := mul_le_mul_of_nonneg_right hi' hH
  linarith only [div_le_div_of_nonneg_right hp (by unfold radiusTime; positivity : 0 ≤ (radiusTime t)^3),
    show 0 ≤ Cubic.Warm.reach N*H/(radiusTime t)^3 by unfold radiusTime; positivity]
end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
