import Critical.TangentThermalVariation
import Critical.TangentThirdPass
import Critical.TangentFlowScaleBounds
import Critical.TangentFlowMonotone

/-! Transport through an annulus in the physical Fourier coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowReducedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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

/-! No bound on the derivative of the zeroth order mean is imposed
in the interior of a block. This coefficient is reconstructed from
the left endpoint and the scalar component of the two-slot source. -/
def LocalMoments (X : TangentV) (j : ℕ) (g H : ℝ) : Prop :=
  ∃ (D : ℝ) (J : ℕ → ℝ), 0 ≤ D ∧ D ≤ Cubic.allowanceScale N ∧
    Cubic.fare J (indices j) (indices (j+1)) (rtime j) (rtime (j+1)) ≤ Cubic.allowanceScale N ∧
    (∀ l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      let V := history X l b
      Cubic.ThermalVariation (Cubic.force ν₀ (Readout.reference (h₀).data) b V)
        (radiusTime b) (radiusTime b) (Cubic.pairCost (2048*(D*g*H))) ∧
      Cubic.Entries ν₀ V (radiusTime b) D g H ∧
      radiusTime b*‖Cubic.avg ν₀ (V 0 0).value‖ ≤ D*g^2) ∧
    ∀ l ∈ Set.Ico (indices j) (indices (j+1)), let x := s.grid.logPoint (l+1)
      Cubic.ThermalVariation (Cubic.paired ν₀ (history X (l+1) x) - Cubic.paired ν₀ (history X l x))
        (radiusTime x) (radiusTime x) (20480*(2048*(J l*(D*g*H)))) ∧
      Cubic.JumpTerms ν₀ (history X l x) (history X (l+1) x) g H x (J l)


variable {d} in
theorem LocalMoments.measured (h : d.LocalMoments X j g H) (hj : j < endIndex)
    (hg : 0 ≤ g) (hh : 0 ≤ H) (hn : Cubic.LargeScale N)
    (hr : Regime C N θ) (ht : θ ≤ 1/400000) (hm : MovingProbes m) :
    d.Measured X j g H := by
  obtain ⟨D,J,hD,hD',hb,hf,hc⟩ := h
  have hp := add_nonneg (sub_nonneg.mpr (d.ordered hj))
    (Finset.sum_nonneg (s:=Finset.Ico (indices j) (indices (j+1))) (f:=J)
      fun l hl => (hc l (Finset.mem_Ico.mp hl)).2.positive)
  have he := hn.prices hD hp hD' hb
  have hy : Cubic.allowanceScale N ≤ Cubic.tinyCost N := by
    rw [← Cubic.LargeScale.power (zero_lt_one.trans_le hr.ready.large)]
    exact le_self_pow₀ hn.one (by decide)
  have hD₁ := hD'.trans hy
  have hD₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD₁ hg) hh
  refine ⟨Cubic.tinyCost N,J,hD.trans hD₁,le_rfl,hb.trans hy,?_,?_⟩
  · intro l hl b hx hu
    obtain ⟨h₁,h₂,h₃⟩ := hf l hl b hx hu
    have hL : Cubic.pairCost (2048*(D*g*H)) ≤ Cubic.pairCost (2048*(Cubic.tinyCost N*g*H)) := by
      unfold Cubic.pairCost
      have ht := Stay.traceMass_nonneg
      gcongr
    refine ⟨h₁.weaken hL (Alarm.Mass.pos _).le,h₂.mono hD₁,h₃.trans
      (mul_le_mul_of_nonneg_right hD₁ (sq_nonneg _)),?_⟩
    refine d.scalar_bound hj X hn hr ht (hl.2.trans (s.scheduled d.fit d.small hj).bound)
      hu.2 hg hh ?_
    have ha := d.partial_mean hm X hj (D:=D*g*H) (J:=J) (by positivity)
      (fun r hr c hv hw => (hf r hr c hv hw).1)
      (fun r hr => ⟨(hc r hr).2.positive,(hc r hr).1⟩) hl hx hu
    refine ha.trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right he (mul_nonneg hg hh)))
    unfold Cubic.pairCost Cubic.fare
    ring
  intro l hl
  obtain ⟨he,hj⟩ := hc l hl
  refine ⟨he.weaken ?_ (Alarm.Mass.pos _).le,hj⟩
  have ht := hj.positive
  gcongr
end Board
end Gauge
end Critical.Shield.Method.Vary


