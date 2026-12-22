import Critical.AnnulusFreeTerminalPast
import Critical.AnnulusFreeTerminalCharge
import Critical.TangentDuoSpinPulse
import Critical.TangentDuoSpinExcursions
import Critical.TangentDuoWork

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance remoteSpinLateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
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
variable (d : FlatBoard h θ D₀)
local notation "Ix" => Tag d.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => d.grid.part.count
local notation "level" => fun i => s.grid.firstFace (d.grid.atTime i)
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
local notation "pairs₀" => FlatTape.pairSet d.grid d.ready h

open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical

local notation "L₁" => annulus A θ
local instance remoteSpinLateSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance remoteSpinLateBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => d.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even


variable {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ] {k l : ℕ}
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
local notation "rad" => d.grid.scale
local notation "rk" => s.flat_shot d.grid

theorem spin_axis_transfer (hd : DecisionJets W φ m B)
    (hs : ∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z)
    (hv : d.EarlierSize i X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) H c) (hH : 0 < H)
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hil : (level) j ≤ (level) i) (hi : (level) i < s.grid.k) (p : Ends)
    (hxy : dist p.1 p.2 ≤ A^3*rad i/2)
    (hx : R/240 ≤ dist p.1 p.2)
    (a : PulseLensCharges q)
    (hp : Alarm.Thermal.Slender (d.grid.atTime i)) (hb : 4*(d.front j).S ≤ (d.front i).S)
    {Y : ℝ} (hh : d.EarlierTest i X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) (rk j) H c (rad i) Y a.κ R) :
    let Q := d.spinQuiet ((level) j) i p.1
    Capped ((ν₀).restrict Q) 128 (fun z =>
      Reading.report (d.front i).positive (d.spinEarlier i X z) p)
      (2*relayPrice a A c H (d.front j).S (rad i) Y R) := by
  intro Q
  let b := d.front j
  let a' := d.front i
  let f := chilled a' b
  let g := d.earlierRead i X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) (rk j) (f p.1) (f p.2)
  have ht : 0 < rad i := Real.exp_pos _
  have ht₀ : a'.S = (rad i)^2 := d.front_radius i
  have hu : rad i ≤ 1 := hp.1
  have hb' : b.S ≤ a'.S := by unfold b a'; linarith only [hb,(d.front j).positive]
  let τj := rk j
  let τi := rk i
  have hQ : MeasurableSet Q := terminalCalm_measurable h _ hi.le _ _
  have hsafe : Q ⊆ h.safe ((level) i) := fun _ hz => hz.1
  have hrest (z : ℕ → Ω) (hz : z ∈ Q) (x : UnitTorus) (hmem : x ∈ ({p.1,p.2}:Set UnitTorus)) :
      Rest h ((level) j) ((level) i) x (A^2*rad i) z := by
    refine terminalCalm_shift (x:=p.1) (t:=d.grid.atTime i) ?_ hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hmem
    rcases hmem with rfl|rfl
    · rw [dist_self]; have := s.pos; positivity
    rw [dist_comm]; exact hxy
  obtain ⟨hl₁,_⟩ := a.legs h τj.bound τi.bound τj.arc τi.arc hp hb
  have ht' := d.spin_approx hd hs j i i hv hr hβ hil p hQ hsafe hrest hu a.hD a.hγ
    a.hL a.hκ (a.shell h τi.bound τi.arc hp) hl₁ (fun {_ _} hz => by
      exact a.patch h hil τi.bound τj.arc τi.arc hp hz hb')
  have he' : Capped ((ν₀).restrict Q) 128 g (legCost a.hκ a.L (rad i) b.S Y R) :=
    (d.earlier_trace_remote τj (hil.trans_lt hi) hv hH hh hx a.hκ ht hu a.hL
      (F:=f p.1) (G:=f p.2) (hl₁ p.1) (hl₁ p.2)).mono_measure
      (Measure.restrict_mono (hsafe.trans (Shot.later_safe h hil)) le_rfl)
  have hh' : Capped ((ν₀).restrict Q) 128
      (fun z => ((a'.S^3:ℝ):ℂ)*g z)
      (((rad i)^2)^3 * legCost a.hκ a.L (rad i) b.S Y R) := by
    rw [←ht₀]
    refine he'.weighted (pow_nonneg a'.positive.le 3) (.of_forall fun z => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg a'.positive.le 3)]
  have hx' := ht'.add hh' (by decide)
  refine (hx'.mono ?_).major (.of_forall fun z => ?_)
  · change relayPrice a A c H (d.front j).S (rad i) Y R ≤ _
    exact le_mul_of_one_le_left hx'.choose_spec.1.pos (by norm_num)
  rw [sub_add_cancel]
  exact le_rfl


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
