import PaperAlignment.PowerNaturalPhysical
import Critical.AnnulusFreeCrudeCells
import Critical.AnnulusFreeApertureCommutation
import Critical.AnnulusEvenBound

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory PAM4D FixedMass Set Filter Topology Metric
open scoped FixedMass InnerProductSpace
local instance natWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open Cylindrical Cylindrical.Channel Cylindrical.Local
open Shield.Method.Vary.Gauge.Room
open private first_beam from Critical.AnnulusFreeApertureCommutation

variable {l : ℕ} {r R : ℝ} (b : Seed.Cover r) (j : Fin b.n)

theorem cell_of_beam (hr : r ≤ R) (u : Directions l) :
    crudeCell b j (beams l (b.center j) R u) = crudeCell b j u := by
  rw [first_beam]
  let w := shutter l (b.center j) R
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [crudeCell_ae b j (w.restrict u) i, crudeCell_ae b j u i,
    cut_ae (closedBall (b.center j) R) measurableSet_closedBall (u i)] with z hz hz' h
  change (w.restrict u i) z = _ at h
  rw [hz,hz']
  by_cases hu : z ∈ b.label ⁻¹' {j}
  · rw [indicator_of_mem hu,indicator_of_mem hu,h,indicator_of_mem]
    change b.label z = j at hu
    exact closedBall_subset_closedBall hr (hu ▸ b.near z)
  rw [indicator_of_not_mem hu,indicator_of_not_mem hu]

theorem cell_bound_of_beam {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Directions l} {H : ℝ} {p : ℕ} (hr : r ≤ R)
    (h : Even.Bound μ p (fun z => beams l (b.center j) R (X z)) H) :
    Even.Bound μ p (fun z => crudeCell b j (X z)) H := by
  have he : (fun z => crudeCell b j (X z)) =
      (fun z => crudeCell b j (beams l (b.center j) R (X z))) :=
    funext fun _ => (cell_of_beam b j hr _).symm
  rw [he]
  exact h.major ((crudeCell b j).continuous.comp_aestronglyMeasurable h.measured)
    (.of_forall fun _ => crudeCell_norm b j _)

end Critical.Tangent.FreeSum
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance naturalCellsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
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
local instance naturalCellsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance naturalCellsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ
open Cubic.Warm
set_option Elab.async false

/-- The order on the full sample input is exactly the order on each cell,
both before and after averaging over offsets. -/
theorem T_onemotion_natural_cells (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ D₀ N : ℝ, 0 < θ → ∀ p : ℕ, 4 ≤ p →
      ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State} {h : s.Room (-A,x,0)}
        (b : FlatBoard h θ D₀), Trajectory.Body.Safe β (2*J) A x →
        Through (s.sample x) P (-β*A) (2*R) →
        ∀ {X : Column} {H : ℝ}, 0 ≤ H →
        ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 X‖ ≤ Real.exp (7*A)*H →
        (forward (Tangent.Radii.radius A A θ 0) x.2.1 X ≠ 0 → |Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X| ≤ H) →
        ∀ i < b.grid.part.count, ∀ {V L : ℝ}, Real.exp (-A) * H ≤ V →
        0 ≤ L →
        let u := s.flat_shot b.grid i
        (∀ y : Atom, eLpNorm (fun z => Reading.report (h.contact u.bound u.arc).positive
          (b.earlierMark i X (forward (Tangent.Radii.radius A A θ 0) x.2.1 X)
            (Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X) u z) y) p (ν₀) ≤
          ENNReal.ofReal L) →
        ∀ {r : ℝ} (S : Seed.Cover r) (j : Fin S.n), r ≤ b.grid.scale i →
        let v := naturalPowerConstant (p-4) D₀ * (1+Real.log A)^10 * (L/(x.2.1*A^θ)) + A^(-N)*V
        (∀ t, Even.Bound (ν₀) p (fun z => Room.crudeCell S j (b.turnStep i X t z)) v) ∧
        Even.Bound (ν₀) p (fun z => Room.crudeCell S j (∫ t, b.turnStep i X t z)) v := by
  filter_upwards [T_onemotion_natural W φ] with β hβ
  filter_upwards [hβ] with B hB
  obtain ⟨q,m,hg,he⟩ := hB
  refine ⟨q,m,hg,?_⟩
  filter_upwards [he] with R hR
  filter_upwards [hR] with J hJ
  intro θ D₀ N hθ p hp
  filter_upwards [hJ θ D₀ N hθ (p-4)] with A ha
  intro s x h b hx ht X H hH hf hs i hi V L hv hl u hd r S j hr v
  have he : NaturalOrder.order (p-4) = p := by rw [NaturalOrder.order_eq];omega
  have hu : b.NatSignalAt (p-4) i X u L := by
    intro y
    rw [he]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hd y)
  have hm := ha b hx ht hH hf hs i hi hv hl hu (S.center j)
  dsimp only at hm
  rw [he] at hm
  exact ⟨fun t => cell_bound_of_beam S j hr (hm.1 t),cell_bound_of_beam S j hr hm.2⟩

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
