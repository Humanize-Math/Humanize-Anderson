import PaperAlignment.ShapeSolveSound
import PaperAlignment.ShapeSolveEighthSeed
import PaperAlignment.ShapeSolveActive
import PaperAlignment.ShapeJumpViewJob
import PaperAlignment.ShapeSweepBroad
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveSlotFinalOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1200000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1



variable {σ g H M R : ℝ} {X : Bloc}

open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

open Cubic.Warm
open Board (Reachable ReadySwitch)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual

open Match.ShapeSolve
open Board (PointRoom)
open Tangent.Match
local notation "d₀" => shapeSensor board.room board.fit board.small (upperValue board)
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise
local notation "endLevel" => F.grid.firstFace (-Critical.Budget.a*A)
local notation "scanScale" => normalization A (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))
local notation "μ₀" => Sensor.law (d₀) (j+1)

open Tangent.Even
local notation "v₀" => arcDirectionAt (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))

open Board
variable {k : ℕ}

variable {i l : ℕ} {D γ : ℝ}
open Even.Pieces Room
local notation "cost₀" => m.cost (Gauge.grid (stage)) (⌊A⌋₊:ℝ) i
local notation "blend" => Critical.TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)
local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
open scoped ContinuousMap
local instance solveSlotFinalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveSlotFinalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical
open Shot
local notation "Z₀" => (ℕ → Ω)
local notation "Dᵣ" => UnitTorusDomain
local notation "sizeᵢ" => A^3*(rad i)

variable {o n r : ℕ} {L : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]
local notation "PT" => UnitTorus × UnitTorus
open Move

/-- The gate clipping constant and the lifetime of the old-panel test are fixed
before the large physical length is chosen. The number of retained intervals
may depend on τ, but is independent of the length and of the interpolation. -/
theorem scheduled_rows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hg₀ : ∀ᶠ A in atTop, Nonempty (ShapeGauges W φ ψ m B A))
    {K₀ : ℝ} (wide : Critical.Shape.Sweep.Broad W φ ψ m B K₀) (J : ℝ) :
    ∀ᶠ R in atTop, ∀ {C K τ M : ℝ}, 0 < τ → τ ≤ 1/5000000000 →
    (∀ n r : ℕ, ViewJob W φ ψ m B J R C K τ M n r) →
    ∃ c F' : ℝ, 0 < c ∧ Schedule W φ ψ m .rows B J R C K τ M c F' := by
  filter_upwards [shape_calibrated_all W φ ψ m hB family wide.base wide.high hT hh hδ hu hg₀ J,
    shape_mid_power W φ ψ m hB family K₀ wide.bump hT hh hδ hu wide.width wide.localized,
    shape_arcPrices W φ ψ m hB family K₀ wide.bump hT hh hδ hu wide.width wide.localized,
    ready_cloud W φ ψ m hB family wide.twice hT hh hδ hu J] with R hcal hmid harc hcloud
  intro C K τ M hτ he hview
  obtain ⟨n,_,hs⟩ := hcloud
  obtain ⟨r,hr⟩ := exists_nat_gt (2/τ)
  have hr' : 2 ≤ τ*r := by
    rw [mul_comm]
    exact (div_le_iff₀ hτ).mp hr.le
  obtain ⟨c,F',hc,hquiet⟩ := quiet_rows W φ ψ m hB family.profiles hh K₀ hu hτ M
  refine ⟨c,F',hc,?_⟩
  have hh' : τ ≤ 1/100000000 := by linarith only [he]
  filter_upwards [hcal,hmid J hτ hh',harc J,hs r,hquiet,
    work_box W φ ψ m B J hu K,initial_eighth W φ ψ m B J hu K,
    late_eighth W φ ψ m hB family.profiles hh n r τ M,hview n r]
    with A hcal hmid harc hs hquiet hw hz hl hv
  intro F r₀ x₀ board h hg hq hsup hfree hstate hplate hthrough hpulse hgood
  have hsafe : board.SafeCost := fun _ hi => board.free_safe hfree hi
  have hcert := hcal board hplate hthrough hq hsafe hpulse
  have hprice := hmid r₀.property board (neg_neg A) hstate hthrough
  have hE : board.ArcPrices (historyExponent m+52) := harc r₀.property board (neg_neg A) hstate hthrough
  have hs' := hs board hplate hthrough
  have hv' := hv board h hg hq hsup hfree hstate hplate hthrough hpulse hgood
  intro a b Y ht hstart x X j hj H hX
  obtain ⟨ha,hb,hY⟩ := hw board hplate hq hfree hpulse ht
  refine hquiet board hplate hsafe hcert hpulse hprice h hg hq ha hb hY x hj hX ?_
  intro hn
  cases j with
  | zero => exact hz board he hpulse hplate hfree h hg hq ht x hj
  | succ k =>
    have hp := hv' a b Y ht hstart x k hj hX hn
    exact hl board he hplate hsafe hcert hpulse hs' hr' hE h hg hq ha hb hY x hj hX hp

end ShapeGauges
end Critical.Shield.Method.Vary
end
