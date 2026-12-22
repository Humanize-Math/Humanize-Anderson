import Critical.SpatialRestartOrbitTerminalAverage
import Critical.AnnulusResponseMeas
import Critical.AnnulusMeasured
import Critical.AnnulusCharge
import Critical.AnnulusDirect
import Critical.AnnulusCriterion





noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitTerminalMeasuredInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000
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
local instance orbitTerminalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orbitTerminalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

def turnArm (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) : Op →L[ℝ] Op where
  toFun T := (((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * (T * a.G z))
  map_add' T U := by rw [add_mul,mul_add,smul_add]
  map_smul' c T := by rw [smul_mul_assoc,mul_smul_comm,smul_comm,RingHom.id_apply]
  cont := by fun_prop

def turnTest (i : ℕ) (z : ℕ → Ω) : D₁ →L[ℝ] Op :=
  (turnArm (b.front i) z).comp (h.jointRate (π₁) ((level) i) z)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem turnTest_meas (i : ℕ) : StronglyMeasurable (b.turnTest i) := by
  let p := s.flat_shot b.grid i
  let a := b.front i
  letI : SecondCountableTopology ((D₁) →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (D₁)).symm.isometry.isEmbedding.secondCountableTopology
  let V := h.jointInput (π₁) p.bound
  have hm := Shot.inverse_strong (model a) (p.potential_strong h)
  let T := Tangent.Region.compressed a.G V.rate
  have hs : StronglyMeasurable T :=
    noise_measured (R:=a.G) (L:=V.rate) V.measured_rate hm (model a).compact
  have he : b.turnTest i = fun z => -((a.base^2)⁻¹:ℝ) • T z := by
    funext z
    apply ContinuousLinearMap.ext
    intro u
    have hi : h.jointRate (π₁) ((level) i) z u = V.rate z u := by
      rw [Room.jointRate,dif_pos (show (level) i ≤ s.grid.k from p.bound)]
    change (((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * (h.jointRate (π₁) ((level) i) z u * a.G z)) =
      -((a.base^2)⁻¹:ℝ) • -(a.G z * V.rate z u * a.G z)
    rw [hi,neg_smul,smul_neg,neg_neg,mul_assoc]
    exact Complex.coe_smul _ _
  rw [he]
  exact hs.const_smul (-((a.base^2)⁻¹:ℝ))

theorem turnStep_strong (i : ℕ) (X : Column) :
    StronglyMeasurable (Function.uncurry (b.turnStep i X)) := by
  let F := (b.terminalMotion (i+1) X).perturb
  let V (p) (q : (ℕ → Ω) × UnitTorus) := F.term q.2 p q.1
  have hm (p) : StronglyMeasurable (V p) :=
    measured_term W (b.terminalMotion (i+1) X).measures (((pairs₀) (i+1)).stencil (last)) p
  have hs := Finset.stronglyMeasurable_sum (b.batch (i+1) i) (fun p _ => hm p)
  exact (hs.comp_measurable measurable_swap).const_smul (Shot.factor A (r₀) w.2.1.2.1 X)

theorem turnShift_report (i : ℕ) (X : Column) (p : Atom) (t : UnitTorus) (z : ℕ → Ω) :
    b.turnShift i X p t z =
      Reading.report (b.front i).positive (b.turnTest i z (b.turnStep i X t z)) p := by
  let a := b.front i
  let U := h.jointRate (π₁) ((level) i) z (b.turnStep i X t z)
  have he := pulse_jump a z p 0 (fun _ => U)
  simp only [Pi.zero_apply,sub_zero,pulseChange] at he
  refine he.symm.trans ?_
  change Reading.jump a z U p = Reading.report a.positive
    ((((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * (U * a.G z))) p
  rw [Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,inner_smul_right,
    ← Shot.green_symm,Reading.jump,div_eq_mul_inv,Complex.ofReal_mul,mul_assoc]
  rfl

theorem turnShift_meas (i : ℕ) (X : Column) (p : Atom) :
    Measurable (Function.uncurry (b.turnShift i X p)) := by
  let U (q : UnitTorus × (ℕ → Ω)) := b.turnTest i q.2 (b.turnStep i X q.1 q.2)
  have hu : StronglyMeasurable U :=
    (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
      (((b.turnTest_meas i).comp_measurable measurable_snd).prodMk (b.turnStep_strong i X))
  have hc : Continuous (fun T => Reading.report (b.front i).positive T p) := by
    unfold Reading.report physicalHeatSmoothedKernel
    fun_prop
  have he : Function.uncurry (b.turnShift i X p) = fun q => Reading.report (b.front i).positive (U q) p :=
    funext (fun q => b.turnShift_report i X p q.1 q.2)
  rw [he]
  exact (hc.comp_stronglyMeasurable hu).measurable

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
