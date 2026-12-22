import Critical.SpatialRestartReadFinish
import Critical.TangentSlotNearMix
import Critical.TangentSlotReturn
import Critical.SpatialRestartRelayPass
import Critical.SpatialRestartRelayProfile
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance relayReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {i l : ℕ} {c : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance relayReadSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance relayReadBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot


/-- Conditional copies yield close normalized heat measurements throughout each eligible cell.
The test region is fixed by the walk, while the two-copy error is uniform over both endpoints. -/
theorem relay_read (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hm : m.Profiles) (K : ℝ)
    (hloc : ∀ᶠ v in 𝓝[>] (0:ℝ), m.Localized v 1 K) (hh : 103 < m.H)
    (c : ℝ) (hθ : 0 < θ) :
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ {A C J : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      DecisionJets W φ m B → d.DecisionSignals → w ∈ Plate β J A →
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
      d.Scalable X H c → forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≠ 0 →
      d.PulseSlope (j-(pdepth θ 32+1)) (frozenExponent q m.H K) →
      d.room.self_of_nhds.Activation (level s N θ j)
        (Real.exp (-A/50)) →
      d.RelayPrevious X j H →
      ∀ (t : UnitTorus) (i : Local.Lattice.Site (Tangent.Radii.order N A θ j)) (p : Ends),
      NearPair (t + Local.Lattice.center i) p (3/2*(M*Real.log N*Tangent.Radii.radius N A θ j)) →
      let S := d.room.self_of_nhds.safe (level s N θ j)
      Capped ((d.savedLaw hj t i).restrict (S ×ˢ S)) 128 (d.reportDelta hj.le hj.le X p)
        (N^(-1/6:ℝ)*H) ∧
        Capped ((d.savedLaw hj t i).restrict (S ×ˢ S)) 2 (d.reportDelta hj.le hj.le X p)
          (N^(-64:ℝ)*H) := by
  obtain ⟨o,ho,hprofile⟩ := relay_profile W φ m hB hm θ
  obtain ⟨u⟩ := Room.pulse_lens_charges q
  obtain ⟨v⟩ := Room.pulse_initial_lenses q
  filter_upwards [eventually_ge_atTop (relayWidth u),eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (relayThreshold v.γ o)] with M hM hM' hm₀
  filter_upwards [hprofile M,
    relay_pass W φ m hB u v hM (zero_lt_one.trans_le hM') hθ c o ho hm₀,
    relay_budget W φ m B K hloc hh M c hθ u.hκ]
    with N hp hr hb A C J w s d hd hs hw j hj hsafe hcert h hg hq a b ha hb' x e d₀ X H hv
      hne hx hact hprev
  have hn := d.trial_request h hg hq ha hb' x hj.le
  have hH : 0 < H := pos_of_mul_pos_right ((norm_pos_iff.mpr hne).trans_le hn) (Real.exp_pos _).le
  refine hr d hd hs hw h hj hH hv hact ?_
    (hb d hd hs hw hj hsafe hcert h hg hq ha hb' x hv hne hx) hprev
  intro hj'
  have ht := Real.log_le_log (d.fit.pos hj.le) (d.fit.site_le h (Nat.le_succ j) hj)
  have he := hp d hw hj hj'
    ⟨le_rfl, d.level_le hj (Nat.le_succ j) h⟩ (s.scheduled d.fit d.small hj.le).arc
    ht hsafe (fun i _ hi => hcert i hi) h hg hq ha hb' x
  dsimp only at he
  rw [Real.exp_log (d.fit.pos hj.le), ←d.site_time hj.le] at he
  exact ⟨fun z => he.2.1 (restore W z), he.2.2.1, he.2.2.2⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
