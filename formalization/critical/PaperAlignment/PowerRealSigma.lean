import PaperAlignment.PowerRealCells
import PaperAlignment.PowerRealResmooth
import PaperAlignment.PowerCrudeMeasRow
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance realSigmaInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance realEarlierSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance realEarlierBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ
open Cubic.Warm
set_option Elab.async false


theorem earlier_global_meas (k : ℕ) (X : Column) (v : Input) (c : ℝ) (r : s.Shot y) :
    AEStronglyMeasurable (b.earlierMark k X v c r) (ν₀) := by
  let a := h.contact r.bound r.arc
  have hb : StronglyMeasurable a.b.V := by
    have hh := s.potential_meas (s.grid.firstFace y) w
    rw [funext (h.potential (s.grid.firstFace y))] at hh
    exact hh
  have hg := green_meas a hb
  have hi := insertion_meas a hb v.2.1
  have hm := (b.terminalMotion k X).measured
  obtain ⟨V,hV,he⟩ := h.field_version (coord ((last)+1)) r.bound hm
  have hh : AEStronglyMeasurable
      (fun z => (b.terminalMotion k X).response (s.grid.firstFace y) z * a.G z) ν₀ := by
    refine (Room.measured_compact hV hg.aestronglyMeasurable
      (.of_forall (Room.frozen_green_compact a))).congr ?_
    exact he.mono fun z hz => congrArg (· * a.G z) hz
  have ht := h.tangent_global_meas b.room v r.bound
  have hf : AEStronglyMeasurable
      (fun z => b.earlierJet k X v c (s.grid.firstFace y) z * a.G z) ν₀ := by
    simp only [earlierJet,Room.correctedJet,sub_mul,smul_mul_assoc]
    exact (ht.mul hg.aestronglyMeasurable).sub (hh.const_smul (c:ℂ))
  exact (hg.aestronglyMeasurable.mul
    (hi.aestronglyMeasurable.add hf)).const_smul ((-(a.base^2)⁻¹ : ℝ):ℂ)


/-- The input can be measured with any of the paper's smoothing ratios,
at precisely the same real order as the cell estimate. -/
theorem T_onemotion_real_sigma (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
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
        let a := h.contact u.bound u.arc
        ∀ {σ₀ : ℝ} (hσ : 0 < σ₀), σ₀ < 1/32 →
        (∀ y : Atom, eLpNorm (fun z => ((a.S^3:ℝ):ℂ) *
          physicalHeatSmoothedKernel (mul_pos a.positive hσ)
          (b.earlierMark i X (forward (Tangent.Radii.radius A A θ 0) x.2.1 X)
            (Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X) u z) y) (ENNReal.ofReal p) (ν₀) ≤
          ENNReal.ofReal L) →
        ∀ {r : ℝ} (S : Seed.Cover r) (j : Fin S.n), r ≤ b.grid.scale i →
        let v := realPowerConstant (p-4) D₀ * (1+Real.log A)^10 * (L/(x.2.1*A^θ)) + A^(-N)*V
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
  intro s x h b hx ht X H hH hf hs i hi V L hv hl u a σ₀ hσ hu hd
  refine ha b hx ht hH hf hs i hi hv hl ?_
  have hτ : a.S*σ₀ < a.S/16 := by
    rw [div_eq_mul_inv]
    exact mul_lt_mul_of_pos_left (hu.trans (by norm_num)) a.positive
  have hm := b.earlier_global_meas i X (forward (Tangent.Radii.radius A A θ 0) x.2.1 X)
    (Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X) u
  have hres := Even.real_resmooth hm (mul_pos a.positive hσ) (lt_trans (mul_pos a.positive hσ) hτ) hτ hl hp ((a.S^3:ℝ):ℂ) hd
  exact hres

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
