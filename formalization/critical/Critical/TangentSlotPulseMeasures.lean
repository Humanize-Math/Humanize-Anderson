import Critical.TangentSlotPulseShared
import Critical.TangentSlotPulseEntry
import Critical.TangentSlotPulseRotate
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseMeasuresFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotPulseMeasuresSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulseMeasuresBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)



theorem rotated_measured (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (r n b : ℕ) (θ M c : ℝ) {χ : ℝ} (hχ : 0 < χ) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → w ∈ Plate β J A →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
      d.SafeCost → (∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A θ, d.Calibrated hi) →
      ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64) {a b' : ℝ}, |a| ≤ N →
        |b'| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      ∀ x : TangentV,
      let e := h.geometry d.fit hg hq
      let d₀ := e.budget h.ready
      let X := Tangent.Match.trial a b' d₀.g x
      let H := d.request d₀ e.size x X j
      d.Scalable X H c → d.EarlierGuards d₀ e.size x X j (r+2*n*b+2) χ →
      ∀ {f u E}, 5 ≤ f → d.RotatedSlices hj X r f n b u H χ E →
      d.MeasuredSlices hj X r f n b u H χ E := by
  let o := r+2*n*b+2
  filter_upwards [short_prefix_price W φ m hB hp o θ M hχ,shared_pulse W φ m B c hχ o]
    with N h₁ h₂ A C J w s d hs hw j hj hsafe hc h hg hq a b' ha hb x e d₀ X H hm he
      f u E hf hv hne l hl hgap
  obtain ⟨hold,hp⟩ := hv hne l hl hgap
  refine ⟨hold,?_⟩
  intro i hi hi' hmin hmax p y hπ V U S
  refine ⟨fun hjo => h₁ d hs hw hj hsafe hc h hg hq ha hb x hi'
    (hi.trans (Finset.mem_Ico.mp hl).2) hjo p E,?_⟩
  intro ho k hk hr hκ
  have ht := d.before_pulse h hj hl hi hf hmin
  have hu := h₂ d hs h hg hq hj x X hm he hi' ht hk hr p E
  have hv := hp ho i hi hi' hmin hmax k hk hr p
  have hh := hu.add hv (by decide)
  rw [←add_div,add_halves] at hh
  rw [d.pulse_shift hκ hπ X i y p]
  exact hh.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)

end Board
end Gauge
end Critical.Shield.Method.Vary
