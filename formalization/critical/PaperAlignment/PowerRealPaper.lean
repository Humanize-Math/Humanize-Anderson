import PaperAlignment.PowerRealTangent
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance realInversePaperInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 450000
set_option maxRecDepth 3500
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


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}


open FreeSum
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h


open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical


local notation "L₁" => annulus A θ
local instance realInversePaperSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance realInversePaperBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ
open Cubic.Warm
set_option Elab.async false


/-- Same-order local moment bound with the actual physical inverse legs
on both sides of the incoming inverse variation. The constant 4 is independent
of scale, heat ratio and velocity, and applies before and after averaging. -/
theorem T_onemotion_real_inverse (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ D₀ N : ℝ, 0 < θ → ∀ p : ℝ, 4 ≤ p →
      ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State} {h : s.Room (-A,x,0)}
        (b : FlatBoard h θ D₀), Trajectory.Body.Safe β (2*J) A x →
        Through (s.sample x) P (-β*A) (2*R) →
        ∀ {X : Column} {H : ℝ}, 0 ≤ H →
        ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 X‖ ≤ Real.exp (7*A)*H →
        (forward (Tangent.Radii.radius A A θ 0) x.2.1 X ≠ 0 → |Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X| ≤ H) →
        ∀ i < b.grid.part.count, ∀ {V L : ℝ}, Real.exp (-A) * H ≤ V →
        0 ≤ L →
        let u := s.flat_shot b.grid i
        ∀ {σ₀ : ℝ} (hσ : 0 < σ₀) (hlim : σ₀ < 1/32),
        letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
        (∀ y : Atom, eLpNorm (fun z =>
          b.physicalStep i X (forward (Tangent.Radii.radius A A θ 0) x.2.1 X)
            (Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X) u z y) (ENNReal.ofReal p) (ν₀) ≤
          ENNReal.ofReal L) →
        ∀ {r : ℝ} (S : Seed.Cover r) (j : Fin S.n), r ≤ b.grid.scale i →
        let v := realPowerConstant (p-4) D₀ * (1+Real.log A)^10 * (4*L/(x.2.1*A^θ)) + A^(-N)*V
        (∀ t, MemLp (fun z => Room.crudeCell S j (b.turnStep i X t z)) (ENNReal.ofReal p) (ν₀) ∧
          eLpNorm (fun z => Room.crudeCell S j (b.turnStep i X t z)) (ENNReal.ofReal p) (ν₀) ≤
            ENNReal.ofReal v) ∧
        MemLp (fun z => Room.crudeCell S j (∫ t, b.turnStep i X t z)) (ENNReal.ofReal p) (ν₀) ∧
        eLpNorm (fun z => Room.crudeCell S j (∫ t, b.turnStep i X t z)) (ENNReal.ofReal p) (ν₀) ≤
          ENNReal.ofReal v := by
  filter_upwards [T_onemotion_real_cells W φ] with β hβ
  filter_upwards [hβ] with B hB
  obtain ⟨q,m,hg,he⟩ := hB
  refine ⟨q,m,hg,?_⟩
  filter_upwards [he] with R hR
  filter_upwards [hR] with J hJ
  intro θ D₀ N hθ p hp
  filter_upwards [hJ θ D₀ N hθ p hp] with A ha
  intro s x h b hx ht X H hH hf hs i hi V L hv hl u σ₀ hσ hlim
  letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
  refine fun hd => ?_
  refine ha b hx ht hH hf hs i hi hv (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hl) ?_
  exact b.report_of_physicalStep i X (forward (Tangent.Radii.radius A A θ 0) x.2.1 X)
    (Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X) u hp hl hd

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
