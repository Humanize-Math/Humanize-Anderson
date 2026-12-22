import Critical.AnnulusFrozenBill
import Critical.AnnulusBallSpread
import Critical.AnnulusFrozenLedger
import Critical.AnnulusEvenCell
import Critical.AnnulusHeatCondition

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenDepthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance annulusFrozenDepthSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenDepthBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}




def depth (θ : ℝ) : ℕ := ⌈45/θ⌉₊

theorem bounded_depth (h : Fit N A θ) (hN : 2 ≤ N)
    (hj : j ≤ endIndex) (hi : i ≤ j) (ht : rad j ≤ A^22*rad i) :
    j ≤ i + depth θ := by
  have hn := zero_lt_one.trans h.positive
  have ha := hn.trans_le h.low
  have hL : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
  have hA : Real.log A ≤ 2*Real.log N := by
    have hu := Real.log_le_log ha h.high
    rw [Real.log_mul (by norm_num) hn.ne'] at hu
    linarith
  have hp := Real.log_pos h.positive
  have he : Real.exp (Tangent.Radii.phase N A θ j) ≤
      2*A^22 * Real.exp (Tangent.Radii.phase N A θ i) := by
    have hh := ((h.brackets hj).1.trans ht).trans (mul_le_mul_of_nonneg_left
      (h.brackets (hi.trans hj)).2 (by positivity))
    linarith only [hh]
  have hu := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,
    Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hu
  have hz : ((j:ℝ)-i)*θ ≤ 45 := by
    apply le_of_mul_le_mul_right _ hp
    have hl := mul_le_mul_of_nonneg_left h.step_lo (sub_nonneg.mpr (Nat.cast_le.mpr hi))
    unfold Tangent.Radii.phase at hu
    push_cast at hu
    linarith only [hl,hA,hL,hu]
  have hh : (j:ℝ) ≤ i+(depth θ:ℝ) := by
    have hk : (j:ℝ)-i ≤ 45/θ := (le_div_iff₀ h.power).mpr hz
    linarith only [hk.trans (show 45/θ ≤ (depth θ:ℝ) from Nat.le_ceil _)]
  exact_mod_cast hh

/-- All recursive motion terms use only this bounded number of last
levels, independently of the size of the full grid. -/
theorem late_depth (hj : j < endIndex) (hl : l ∈ between s N θ j)
    (hk : k ≤ j+1) (e : Marker N A θ k)
    (hw : Real.sqrt (s.grid.t (l+1))/A^20 < (d.pairs (hk.trans hj)).radius e) :
    j ≤ (e.1.1 : ℕ) + depth θ := by
  have ha := s.pos
  have hf := d.fit
  have hN : 2 ≤ N := by linarith only [hf.high,s.large]
  have hi := Nat.le_of_lt_succ (e.1.1.isLt.trans_le hk)
  have he : rad j ≤ Real.sqrt (s.grid.t (l+1)) := by
    have hu := (s.scheduled d.fit d.small hj.le).arc.2.trans
      (s.grid.logPoint_mono (Nat.succ_le_succ (Finset.mem_Ico.mp hl).1))
    rw [Mesh.logPoint,min_eq_left (d.between_lt hj hl)] at hu
    exact (Real.log_le_log_iff (hf.pos hj.le) (Real.sqrt_pos.mpr (s.grid.pos _))).mp hu
  have hR : Tangent.Radii.window N M ≤ A^2 := by
    have hs := (d.grids (hk.trans hj)).step
    have hh := Nat.floor_le (by positivity : 0 ≤ N^(θ/2)/2)
    have hq := (Real.rpow_le_rpow_of_exponent_le hf.positive.le
      (show θ/2 ≤ 1 by linarith only [hf.power_le])).trans_eq (Real.rpow_one N)
    change Tangent.Radii.window N M+1/2 ≤ (⌊N^(θ/2)/2⌋₊:ℝ) at hs
    nlinarith only [hs,hq,hh,hf.low,s.large]
  refine bounded_depth hf hN hj.le hi (he.trans ?_)
  rw [show (d.pairs (hk.trans hj)).radius e = Tangent.Radii.window N M * rad e.1.1 from
    (d.pack_radius (hk.trans hj) (d.walk 0 k) e).2.1] at hw
  refine ((div_lt_iff₀ (by positivity : 0 < A^20)).mp hw).le.trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR (hf.pos
    (hi.trans hj.le)).le) (by positivity : 0 ≤ A^20)).trans_eq (by ring)
end Board
end Gauge
end Critical.Shield.Method.Vary
