import PaperAlignment.EarlierRateBoth
import PaperAlignment.EarlierRatePhysical

/-! The two physical charge reductions obtained from the uniform gate comparison. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierRatePairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot


variable {K₀ : ℝ}





variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))




variable {F c ξ U₀ : ℝ} {d}


theorem RateWindow.compare {e : s.Shot y} {E : Set (ℕ → Ω)} {α : ℝ}
    (h : d.RateWindow e E D G L α K F) (hD : 4 ≤ D)
    (x : UnitTorus) (hU : D*Real.exp y ≤ U₀) :
    ∀ᵐ p ∂twins W (testing U₀ x),
    p.1 ∉ E → p.2 ∉ E →
    p.1 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    p.2 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    let ξ := max 0 (historyExponent m+22)
    let c := earlierRateScale α ξ A (U₀/4/Real.exp y)
    (∀ {E' : Set (ℕ → Ω)} {n : ℕ} {Y : (ℕ → Ω) → ℝ},
      d.BareObservation e E' n Y → p.1 ∉ E' → p.2 ∉ E' →
      ∃ H : Finset ℕ, H.card ≤ 2*n ∧ H ⊆ Finset.Ico 0 (s.grid.firstFace y) ∧
        ∀ R ≤ U₀, R ≤ A^3*Real.exp y → ∀ v : Input,
          d.firstCharge x R y p.1 p.2 v ≤
            d.chargeRows x R p.1 p.2 H v (fun j => (h₀).jet v s.surface j p.1)
              (fun j => (h₀).jet v s.surface j p.2) G L c ξ) ∧
    ∀ {i n : ℕ} {hi : i ≤ endIndex} {X : TangentV},
      d.ChangeCells i hi X y n x p.1 → d.ChangeCells i hi X y n x p.2 →
      ∃ H : Finset ℕ, H.card ≤ 2*n ∧ H ⊆ Finset.Ico (ind i) (s.grid.firstFace y) ∧
        ∀ R ≤ U₀, R ≤ A^3*Real.exp y →
          d.changeCharge hi X x R y p.1 p.2 ≤
            d.chargeRows x R p.1 p.2 H (passing w A (r₀) X)
              (d.state hi X p.1) (d.state hi X p.2) G L c ξ := by
  have hh := (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le).trans hU
  filter_upwards [h x hU] with p hp h₁ h₂ hs hs' ξ c
  have hv : d.RateGates e x p.1 p.2 U₀ K F G L c ξ := hp h₁ h₂ hs hs'
  exact ⟨fun hb hz hz' => earlier_charge_initial hv hh hb hz hz',
    fun hz hz' => earlier_charge_changes hv hh hz hz'⟩

#print axioms RateWindow.compare
end Board
end Gauge
end Critical.Shield.Method.Vary