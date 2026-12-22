import Critical.TangentDuoSpinAlign
import Critical.SpatialRestartOrbitTerminalMeasured

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinRotationInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 380000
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
local instance duoSpinRotationSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinRotationBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ





open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A




open Even


variable {x : UnitTorus} (π : Coupling W (shiftNoise x))

def spinTurn (i : ℕ) (X : Column) (z : ℕ → Ω) (t : UnitTorus) :=
  ∑ e ∈ b.batch (i+1) i, (b.terminalMotion (i+1) X).perturb.term t e z

private theorem spin_unscale {D Y : Type} [MeasurableSpace Y]
    [NormedAddCommGroup D] [NormedSpace ℝ D] (U : Y → D) (c : ℝ) (hc : 0 < c)
    (hu : StronglyMeasurable (fun z => c • U z)) : StronglyMeasurable U := by
  have hs : StronglyMeasurable (fun z => c⁻¹ • (c • U z)) := hu.const_smul c⁻¹
  simp only [inv_smul_smul₀ hc.ne'] at hs
  exact hs

theorem spinTurn_meas (i : ℕ) (X : Column) :
    StronglyMeasurable (fun z : UnitTorus × (ℕ → Ω) => b.spinTurn i X z.2 z.1) := by
  exact spin_unscale (D:=(D₁)) _ _ (Shot.factor_pos A (r₀) w.2.1.2.1 X)
    (b.turnStep_strong i X)

variable {b π} in
theorem SpinMoves.shift_turn (hm : MovingProbes m) (hc : h.FrozenMatch)
    (hs : b.ShiftSafe π) {hj : j < endIndex} (hu : b.SpinMoves π j X)
    (t : UnitTorus) :
    ∀ᵐ z ∂π.law, shiftBundle ((last)+1) x (b.spinTurn j X z.1 t) =
      b.spinTurn j X z.2 (t+x) := by
  letI := b.turn_pos hj
  have hi (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) : tile (t+x) i = tile t i + x := by unfold tile; abel
  filter_upwards [ae_all_iff.mpr (fun i => hu.shift_values (hj:=hj) hm hc hs (hi i)),
    ae_all_iff.mpr (fun i => hu.shift_primitive (hj:=hj) hm hc hs (hi i)),
    ae_all_iff.mpr (fun i => b.shifted_noise π hj (hi i)),
    π.left.quasiMeasurePreserving.ae (b.spin_whirl hj X t),
    π.right.quasiMeasurePreserving.ae (b.spin_whirl hj X (t+x))] with z hz h₁ h₂ h₃ h₄
  have hv (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) := b.shifted_basis hj (hi i)
  unfold spinTurn
  rw [h₃,h₄]
  simp only [whirl,map_smul,map_sum,map_sub,hz,h₁,h₂,hv]

private theorem spin_move_integrals {X E : Type} [MeasurableSpace X] {μ : Measure (X × X)}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E]
    (x : UnitTorus) (J : E ≃ₗᵢ[ℝ] E)
    (T : X → UnitTorus → E) (h : StronglyMeasurable (fun z : UnitTorus × X => T z.2 z.1))
    (ht : ∀ t, ∀ᵐ z ∂μ, J (T z.1 t) = T z.2 (t+x)) :
    ∀ᵐ z ∂μ, J (∫ t, T z.1 t) = ∫ t, T z.2 t := by
  letI : MeasurableSpace E := borel _
  letI : BorelSpace E := ⟨rfl⟩
  have ha : Measurable (fun a : UnitTorus × (X × X) => J (T a.2.1 a.1)) :=
    J.continuous.measurable.comp
      (h.measurable.comp (measurable_fst.prodMk measurable_snd.fst))
  have hb : Measurable (fun a : UnitTorus × (X × X) => T a.2.2 (a.1+x)) :=
    h.measurable.comp
      ((measurable_fst.add_const x).prodMk measurable_snd.snd)
  have he : ∀ᵐ z ∂μ, ∀ᵐ t ∂(volume : Measure UnitTorus), J (T z.1 t) = T z.2 (t+x) :=
    (Measure.ae_ae_comm (p:=fun t (z : X × X) => J (T z.1 t) = T z.2 (t+x))
      (measurableSet_eq_fun ha hb)).mp (.of_forall fun t => ht t)
  filter_upwards [he] with z hz
  calc
    _ = ∫ t, J (T z.1 t) := (J.toLinearIsometry.integral_comp_comm _).symm
    _ = ∫ t, T z.2 (t+x) := integral_congr_ae hz
    _ = _ := integral_add_right_eq_self (T z.2) x

theorem spin_moves (hm : MovingProbes m) (hc : h.FrozenMatch) (hs : b.ShiftSafe π)
    (hj : j ≤ endIndex) (X : Column) : b.SpinMoves π j X := by
  induction j with
  | zero =>
    let F := (b.terminalMotion 0 X).perturb
    have ha (t : UnitTorus) : F.active t = ∅ := FlatTape.noPairs b.grid b.ready h
    have hn (z : ℕ → Ω) : F.average volume z = 0 := by
      simp only [Motion.average,Motion.raw,ha,Finset.sum_empty,integral_zero]
    exact .of_forall fun z => by rw [hn,hn,map_zero]
  | succ j ih =>
    letI : IsProbabilityMeasure π.law := π.probability
    have hp := ih (Nat.le_of_succ_le hj)
    have hw := b.prefix_average (Nat.le_succ j) X
    have hq := spin_move_integrals x (shiftBundle ((last)+1) x)
      (b.spinTurn j X) (b.spinTurn_meas j X) (hp.shift_turn (hj:=hj) hm hc hs)
    filter_upwards [hp,hq,π.left.quasiMeasurePreserving.ae hw,
      π.right.quasiMeasurePreserving.ae hw] with z hz ht h₁ h₂
    unfold spinTurn at ht
    rw [← h₁,← h₂,map_sub,hz] at ht
    exact sub_left_inj.mp ht

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
