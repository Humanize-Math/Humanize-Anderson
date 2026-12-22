import Critical.TangentDuoPosted
noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory Modes Lifts Match TwoLoop.Physical TwoLoop.Return.Difference
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance uniformShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 590000

local notation "I" => Grid 4
variable {G : KineticMatrix} {t R : ℝ} {f : I → ℝ}

local notation "Op" => UnitTorusOperator
variable {T : Op}

open Trajectory.FirstContact RealAxis
variable {Y : Type} [MeasurableSpace Y] {β : ℝ} (a b : Contact Y β)
local notation "H" => UnitTorusL2

/-- Only the deterministic zero and kinetic modes interact with the price
of changing the diagonal projection between the two times. -/
theorem scaled_change (h : a.a = b.a) (hG : matrixCube G (1/8))
    (ha : a.a.ω = matrixSymbol G) (ht : a.S ≤ 1) {U : Op} {g : I → ℝ}
    (hf : f = released G b.S T) (hg : g = released G a.S U)
    {A B W : ℝ} (hb : |a.S*f 0| ≤ A) (hu : |a.S*g 0| ≤ A)
    (hp : ‖project f‖ ≤ B) (hp' : ‖project g‖ ≤ B)
    (hv : Fourth.Thermal.Estimate a.S (g-f) (a.S*W))
    (x : UnitTorus × UnitTorus) :
    ‖report a.positive (projected U - carry a b (projected T)) x‖ ≤
      charge * (2*A + 2*B + W) := by
  have h₂ : |a.S*(g 0-f 0)| ≤ 2*A := by
    rw [mul_sub,two_mul]
    exact (abs_sub _ _).trans (add_le_add hu hb)
  have h₃ : ‖project (g-f)‖ ≤ 2*B := by
    rw [map_sub,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hp' hp)
  have h₄ : Fourth.Thermal.limit a.S a.S (g-f) ≤ W := by
    rw [Fourth.Thermal.limit,div_le_iff₀ a.positive]
    exact hv.upper.trans_eq (mul_comm _ _)
  exact (change_thermal a b h hG ha ht hf hg hv x).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₂ h₃) h₄) charge_nn)

end Critical.Tangent.Reading
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance uniformLateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 590000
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

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}

theorem scaled_late {i : ℕ} (X : Column) {F G V T : ℝ}
    (hT : 0 ≤ T) (hm₀ : |Real.exp (b.grid.atTime (i+1))^2*b.terminalSignal i X 0| ≤ F)
    (hm₁ : |b.terminalRows.m (i+1) X| ≤ F)
    (hz : ∀ j ≤ i+1, ‖b.terminalRows.z j X‖ ≤ G)
    (hv : Fourth.Thermal.Estimate (Real.exp (b.grid.atTime (i+1))^2)
      (b.terminalIncrement i X) (Real.exp (b.grid.atTime (i+1))^2*V))
    (hpay : Reading.charge * (2*F + 2*G + V) ≤ T/8)
    (x : UnitTorus × UnitTorus) (h₁ : eLpNorm (b.terminalPosted i X x) 128
      ((ν₀).restrict (h.safe ((level) (i+1)))) ≤ ENNReal.ofReal (T/8)) :
    eLpNorm (b.terminalCentered (i+1) X x) 128 ((ν₀).restrict (h.safe ((level) (i+1)))) ≤
      ENNReal.ofReal (T/4) := by
  let p := s.flat_shot b.grid i
  let r := s.flat_shot b.grid (i+1)
  let a := h.contact r.bound r.arc
  let c := h.contact p.bound p.arc
  let n := Reading.report a.positive
    (Reading.carry a c (Reading.projected (p.expected h (r₀) X))) x
  have hz₀ := hz i (Nat.le_succ i)
  have hz₁ := hz (i+1) le_rfl
  rw [b.terminal_signal_mass] at hm₁
  rw [b.terminal_signal_matrix] at hz₀ hz₁
  have hs : a.S ≤ 1 := under ((b.grid.interval (i+1)).2.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr q.beta.le) s.pos.le))
  have hi₀ : a.S = Real.exp (b.grid.atTime (i+1))^2 := by
    change Real.exp (- -b.grid.atTime (i+1))^2 = _
    rw [neg_neg]
  refine Reading.posted_residue (μ:=ν₀) (S:=h.safe ((level) (i+1))) (W:=T)
    (X:=b.terminalEntry (i+1) X x) (m:=r.centerValue h (r₀) X x) (n:=n)
    hT (b.terminal_centered_meas _ X x) h₁ ?_
  unfold n Shot.centerValue
  rw [← Reading.report_sub]
  exact (Reading.scaled_change a c rfl h.cube rfl hs
    (p.paired_released h b.room (r₀) X) (r.paired_released h b.room (r₀) X)
    (by rw [hi₀];exact hm₀) (by rw [hi₀];exact hm₁)
    hz₀ hz₁ (W:=V) (by rw [hi₀];exact hv) x).trans hpay

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

end
