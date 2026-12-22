import Critical.AnnulusFreeGapWindow
import Critical.AnnulusFreeGapBack
import Critical.AnnulusFreeGapClose
import Critical.AnnulusFreeGapScale
import Critical.AnnulusFreeTerminalAxis
import Critical.TangentDuoSpinSheetFrame

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeGapFinishInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000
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
local instance freeGapFinishSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeGapFinishBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even
local notation "rad" => b.grid.scale i
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance freeGapFinishVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

theorem gap_test (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hd : DecisionJets W φ m B) (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    ∀ᶠ A : ℝ in atTop, ∀ {N C M D₀ J : ℝ} {s : Gauge W φ m B A} {w : Input}
    (_d : Board s w N C M) {h : s.Room w} (b : FlatBoard h θ D₀) {i : ℕ}
    (hi : i < b.grid.part.count) {X : Column} {g H : ℝ},
      w ∈ Plate β J A → A ≤ -w.1 → 0 < H → b.SheetFrame hi X g H → b.SpinAxis hi X H →
      ∀ (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000),
      letI := b.turn_pos hi
      ∀ᵐ t ∂(volume : Measure UnitTorus), b.SpinGapTest hi X (b.turnView hi hl hu) t H := by
  obtain ⟨γ,hγ,hy⟩ := Room.scheduled_slot q Ω
  have hc : 61 ≤ 2*historyExponent m+61 := by linarith only [historyExponent_nonneg m]
  have hw := tendsto_rpow_atTop (show 0 < θ/2 by positivity)
  filter_upwards [hy,Board.proxy_decay hc hγ,Board.switch_ready W φ m B,
    gap_background W φ m B,gap_mesh_eventually q.beta,eventually_ge_atTop (20000000:ℝ),
    hw.eventually (eventually_ge_atTop (2*φ.radius)),
    hw.eventually (eventually_ge_atTop m.d.φ.radius),
    eventually_ge_atTop m.dependency,eventually_ge_atTop (8/β)]
    with A hslot hdec hswitch hback hr hA hφ hm hdep hβ
  intro N C M D₀ J s w d h b i hi X g H hplate hw hH f haxis hl hu
  letI := b.turn_pos hi
  have hn : 64 ≤ A := by linarith only [hA]
  have hβ' : 8 ≤ β*A := (div_le_iff₀' q.beta).mp hβ
  have hp := spin_small_cell f.shortage f.tiny
  have ho : (b.grid.cells ⟨i,hi⟩:ℝ) ≤ Real.exp (2*A) :=
    (b.spin_order_high hi f.log).trans (Real.exp_le_exp.mpr (by linarith only [s.pos]))
  have hcost := spin_sheet_cost hn f.growth hp f.nonneg f.report (historyExponent m)
  have he := gap_outer_price hn hH.le hcost
  have hℓ : 0 ≤ D₀*Real.log A := mul_nonneg (by linarith only [f.cutoff]) (by linarith only [f.log])
  have hℓ' : D₀*Real.log A ≤ A := by
    refine le_trans ?_ hp
    unfold cellPrice
    rw [abs_of_nonneg hℓ]
    exact (show D₀*Real.log A ≤ 2*(D₀*Real.log A+1) by linarith only [hℓ]).trans
      (le_self_pow₀ (by linarith only [hℓ]) (by decide))
  let r := 1/(b.grid.cells ⟨i,hi⟩:ℝ)
  have hfar (p : Atom) (h₁ : A^2*r < dist p.1 p.2) :=
    ((haxis p ((mul_le_mul_of_nonneg_right
      (hℓ'.trans (le_self_pow₀ (by linarith only [hn]) (by decide : (2:ℕ) ≠ 0)))
      (show 0 ≤ r by unfold r; positivity)).trans_lt h₁)).2 h₁).2
  have hh := hslot h (s.flat_shot b.grid i).bound (s.flat_shot b.grid i).arc
    (hswitch s) (b.gap_slot_bound i hA hr)
  refine .of_forall fun t => ⟨hback d b hi hl hu t hplate hβ' ho,?_,?_⟩
  · exact b.gap_missing hi hl hu (by linarith only [hA]) hH.le f.depth hr hℓ hℓ' f.size
      f.account f.report f.rare f.budget f.sharp f.excluded hcost ho f.growth he
      (fun p h₁ h₂ => ((haxis p h₁).1 h₂).2) hfar t
  intro _ j k hk
  exact b.gap_window hi hl hu hn hH.le f.budget f.sharp f.excluded ho he t j
    (b.gap_interior hi hn hℓ') (b.gap_radius hi (by linarith only [hn]) t j k hk)
    (b.gap_twice hi hl hd hw hA hθ hθ' hφ hm hdep f.size hH hh hdec hfar (tile t j))

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
