import Critical.AnnulusFreeRarePaired
import Critical.AnnulusFreeRareStock
import Critical.AnnulusFreeRareMature
import Critical.AnnulusFreeRareRecall
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusRareGatherFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annulusRareGatherSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusRareGatherBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
theorem rare_reports (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hm : m.Profiles) (K : ℝ)
    (hloc : ∀ᶠ v in 𝓝[>] (0:ℝ), m.Localized v 1 K) (hh : 103 < m.H)
    (c : ℝ) (hθ : 0 < θ) :
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ {A C J : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      DecisionJets W φ m B → d.DecisionSignals → w ∈ Plate β J A →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
      d.SafeCost → d.Certified → Regime C N θ → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ {X : TangentV} {H : ℝ}, 0 < H → d.FlatScale X H → d.Scalable X H c →
      (∀ i, j-(pdepth θ 32+1) ≤ i → i ≤ j → d.PulseSlope i (frozenExponent q m.H K)) →
      d.room.self_of_nhds.Activation (level s N θ j) (Real.exp (-A/50)) →
      (∀ k, k+1 = j → d.GreenReadings X k (N^(1/100:ℝ)*H) (greenChoice q).κ) →
      ∀ {D : ℕ} {c' : ℝ}, d.ShelterMeasures hj X H D c' → d.RemoteAlarm hj X H →
      d.NearReports hj X H ∧ d.TightReports hj X H ∧ d.OffAxis hj X H := by
  obtain ⟨o,ho,hprofile⟩ := rare_profile W φ m hB hm θ
  obtain ⟨u⟩ := Room.pulse_lens_charges q
  obtain ⟨v⟩ := Room.pulse_initial_lenses q
  filter_upwards [eventually_ge_atTop (relayWidth u),eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (relayThreshold v.γ o)] with M hM hM' hm₀
  filter_upwards [hprofile M,
    paired_reports W φ m hB u v hM (zero_lt_one.trans_le hM') hθ c o ho hm₀,
    off_axis W φ m (B:=B) u v hM (zero_lt_one.trans_le hM') hθ c o ho hm₀,
    prior_budget W φ m B K hloc hh M c hθ u.hκ]
    with N hp hr hfar hb A C J w s d hd hs hw j hj hsafe hcert h hg X H hH hf hv
      hx hact hprev D c' hpair hal
  have hb₁ := hb d hd hs hw hj hsafe hcert h hg hv hf.velocity hx
    (fun i _ hi => hf.readings i (hi.trans hj.le))
  have hl : j ≤ pdepth θ 32 → d.relayWindow X hj.le H (A^o) := by
    intro hj'
    have ht := Real.log_le_log (d.fit.pos hj.le) (d.fit.site_le h (Nat.le_succ j) hj)
    have he := hp d hw hj hj'
      ⟨le_rfl, d.level_le hj (Nat.le_succ j) h⟩ (s.scheduled d.fit d.small hj.le).arc
      ht hsafe (fun i _ hi => hcert i hi) h hg hf
    rw [Real.exp_log (d.fit.pos hj.le), ←d.site_time hj.le] at he
    exact ⟨fun z => he.2.1 (restore W z), he.2.2.1, he.2.2.2⟩
  have hr' := hr d hd hs hw h hj hH hv hact hl hb₁ hprev hpair
  exact ⟨fun _ t i p h₁ h₂ => (hr' t i p ⟨h₁,h₂⟩).1,
    fun _ t i p h₁ h₂ => (hr' t i p ⟨h₁,h₂⟩).2,
    hfar d hd hs hw h hj hH hv hact hl hb₁ hprev hal⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
