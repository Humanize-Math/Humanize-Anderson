import Critical.TangentSlotNearEarlier
import Critical.TangentSlotNearEarlyWindow
import Critical.TangentSlotNearZero
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearCombinedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotNearCombinedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearCombinedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



/-- Short paths start at the actual microscopic field.  Longer paths use a
single previous heat reading, with no restriction on the directions of the test. -/
theorem combined_silent (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (K : ℝ) (hloc : ∀ᶠ v in 𝓝[>] (0:ℝ), m.Localized v 1 K) (hh : 103 < m.H) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ {θ : ℝ}, 0 < θ → ∀ M c D : ℝ,
    ∀ᶠ N in atTop, ∀ {A C J ρ F : ℝ} {w : Input} {s : Gauge W φ m B A}
      (d : Board s w N θ M),
      DecisionJets W φ m B → d.DecisionSignals → w ∈ Plate β J A →
      1 ≤ F → nearThreshold m φ M ≤ F → ρ ≤ ρ₀ →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
      d.SafeCost → d.Certified →
      ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
        |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      ∀ x : TangentV,
      let e := h.geometry d.fit hg hq
      let d₀ := e.budget h.ready
      let X := Tangent.Match.trial a b d₀.g x
      let H := d.request d₀ e.size x X j
      d.Scalable X H c →
      (pdepth θ 32 < j → d.PulseSlope (j-(pdepth θ 32+1)) (frozenExponent q m.H K)) →
      d.SilentTests X hj w.2.1.2.1 H ρ F D := by
  obtain ⟨a⟩ := Room.lens_charges q
  obtain ⟨b⟩ := Room.initial_lenses q
  refine ⟨min (a.κ/6000) (b.γ/4),
    lt_min (div_pos a.hκ (by norm_num)) (div_pos b.pos (by norm_num)),?_⟩
  intro θ hθ M c D
  filter_upwards [early_window W φ m hB hp b hθ M D, mature_window W φ m B a hθ c D,
    silent_zero W φ m B, earlier_budget W φ m B K hloc hh M c hθ a.hκ]
    with N hu hm hz hf A C J ρ F w s d hd hs hw hF hF' hρ j hj hsafe hcert
      h hg hq u v ha hb x e d₀ X H hv hE
  have hga : 1 ≤ w.2.1.2.1*A := by rw [mul_comm];exact d.origin_lower hw
  have hH : 0 ≤ H := request_pos (d:=d) d₀
    (mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)) x X hj.le
  by_cases hne : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
  · have hin : d.Scalable X 0 c := d.inert hne (p:=128) (c:=c) le_rfl
    exact hz d hj hin hH
  have hH' : 0 < H := by
    refine lt_of_le_of_ne hH ?_
    intro h'
    have h₁ := hv.1
    rw [← h', mul_zero] at h₁
    exact not_le.mpr (norm_pos_iff.mpr hne) h₁
  rcases le_or_gt j (pdepth θ 32) with he|he
  · exact hu d hd hs hw hga hF hF' (le_min_iff.mp hρ).2 hj he hsafe
      (fun i _ hi => hcert i hi) h hg hq ha hb x hH'
  exact hm d hd hs h hw hga hH' hF hF' (le_min_iff.mp hρ).1 hj he hv
    (hf d hd hs hw hj hsafe hcert h hg hq ha hb x hv hne (hE he))


end Board
end Gauge
end Critical.Shield.Method.Vary
