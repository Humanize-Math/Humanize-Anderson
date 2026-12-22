import Critical.TangentDuoSpinSame
import Critical.SpatialRestartMacroCalm
import Critical.SpatialRestartOrbitTerminalPressure
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinRestInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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
local instance duoSpinRestSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinRestBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even


variable {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ] {k : ℕ}
local notation "size" => 15*(D₀*Real.log A)*b.grid.scale i
local notation "H₀" => UnitTorusL2
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) k

theorem spin_rest (hd : DecisionJets W φ m B)
    (hs : ∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z)
    (hi : i < endIndex) (X : Column) (hw : A ≤ -w.1)
    (hl : k < (level) i)
    (hM : 2+2*φ.radius+2*m.d.φ.radius ≤ D₀*Real.log A)
    (hr : 15*(D₀*Real.log A) ≤ A^3)
    (hR : 0 < (size)/5+(cost₀))
    (hP : 2*((size)/5+(cost₀))+2*m.padding φ h.data.i s.grid k ≤ (size))
    (x : UnitTorus) (hp : SharedPrefix W ((level) i) (testing (size) x) μ) :
    let Q := b.spinQuiet k i x
    let V := b.earlierJet i X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) ((level) i)
    ∀ᵐ z ∂μ, z.1 ∈ Q → z.2 ∈ Q →
      ∀ u : UnitTorusDomain, Screen.Supported u (testing ((size)/5) x) →
        s.potentialAt ((level) i) w z.1 (u:H₀) = s.potentialAt ((level) i) w z.2 (u:H₀) ∧
        V z.1 (u:H₀) = V z.2 (u:H₀) := by
  intro Q V
  have hh : 1 ≤ 15*(D₀*Real.log A) := by
    linarith only [hM, φ.radius_nonneg, m.d.φ.radius_nonneg]
  have hv : 0 < b.grid.scale i := Real.exp_pos _
  have hpos : 0 < size := mul_pos (zero_lt_one.trans_le hh) hv
  have hsmall : (size)/5 ≤ A^3*b.grid.scale i := (div_le_self hpos.le (by norm_num)).trans
    (mul_le_mul_of_nonneg_right hr hv.le)
  let v := forward (r₀) w.2.1.2.1 X
  let a := Shot.factor A (r₀) w.2.1.2.1 X
  have hj := (s.flat_shot b.grid i).bound
  have htw := b.spin_twin hd hi X hw (hl.trans_le hj) hl hM x v hp hR hP
  have hq := b.terminal_calm hd hs hl.le hj i X v a x ((size)/5)
  have hsafe : h.safe ((level) i) ⊆ h.safe k := Shot.later_safe h hl.le
  filter_upwards [htw,hp.left.quasiMeasurePreserving.ae hq,
    hp.right.quasiMeasurePreserving.ae hq] with z hz h₁ h₂
  intro hv₁ hv₂ u hu
  obtain ⟨he₁,he₂⟩ := h₁ hv₁.1 (Rest.inside hv₁.2 le_rfl hsmall) u hu
  obtain ⟨he₃,he₄⟩ := h₂ hv₂.1 (Rest.inside hv₂.2 le_rfl hsmall) u hu
  obtain ⟨hp',hq'⟩ := hz.2 (hsafe hv₁.1) (hsafe hv₂.1) (u:H₀) hu
  refine ⟨he₁.trans ((hz.1 (u:H₀) hu).trans he₃.symm),he₂.trans (Eq.trans ?_ he₄.symm)⟩
  simp only [correctedJet,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,hq']
  rw [hp']

theorem spin_rest_inside {x y : UnitTorus} {R r : ℝ} (hd : dist y x ≤ 2*R)
    {u : UnitTorusDomain} (hR : 0 ≤ R) (hr : r ≤ R/5)
    (hu : Screen.Supported u (testing r y)) :
    Screen.Supported u (testing ((15*R)/5) x) := by
  filter_upwards [hu] with v hv hv'
  refine hv (fun h => hv' ?_)
  change dist v y ≤ r at h
  change dist v x ≤ (15*R)/5
  exact (dist_triangle _ y _).trans (by linarith only [hR,h,hd,hr])

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
