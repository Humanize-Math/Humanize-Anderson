import Critical.TransitTrialMovement
import Critical.MeterTrialWindows
import Critical.MeterTrialLines
import Critical.TransitTrialGreenSupply
import Critical.SensorRuns
import Critical.TangentSlotTrial

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance meterTrialSolutionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3200000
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


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Shot.Backheat Room Even.Pieces


open FreeSum

/-- Choose one pair of constants before fixing the two window lengths.
Both sets of estimates use the same centers and the same cutoff. -/
theorem SensorSetup.trial_lines {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hB : 0 < B) (family : Alarm.Family m) (hnorm : Collar.normalized m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hvol : ∀ᶠ N in atTop, RareVolume N) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ C in atTop,
    ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 → ∀ᶠ M in atTop,
    ∃ c F : ℝ, 0 < c ∧ 0 ≤ F ∧ ∀ n r : ℕ, ∀ᶠ N in atTop,
      TrialLines W φ m B J R N C θ M n r c F := by
  have hcov := Gauge.covered family hh hB h.base hδ hβ hT hg hsc
  have hact := pulse_activity W φ m hB family hT hh hδ hβ hg
  have hroom := sound_room W φ m hB family le_rfl h.earlier hT hh hδ hβ hg
  have hjets : DecisionJets W φ m B := sensor_jets W φ m B
  have hwidth : SensorLayout W φ m B :=
    ⟨K,(le_max_right _ _).trans h.width,h.localized⟩
  have hplate := plate_prices W φ m hB family le_rfl h.deep hT hh hδ hβ hg hjets hwidth
  have hcal := calibrated_all W φ m hB family h.base h.full h.half hT hh hδ hβ hg
  have hsup : PulseSupply W φ m B K := mid_power W φ m hB family K
    h.spatial_plus hT hh hδ hβ hg hjets ((le_max_right _ _).trans h.width) h.localized
  have hquiet := hsup.quiet hB family.profiles h.localized hh
  have hviews := h.trial_windows hcover hB family hT hh hδ hβ hg
  have hmove := h.trial_movement hcover hB family hT hh hδ hβ hg
  have hgreen := h.trial_green hcover hB family hT hh hδ hβ hg hjets
  filter_upwards [hcov,hact,hroom,hplate,hcal,hquiet,hviews,hmove,hgreen]
    with R hcov hact hroom hplate hcal hquiet hviews hmove hgreen
  filter_upwards [hcov,hact,hroom,hplate,hcal,hquiet,hviews,hmove,hgreen]
    with J hcov hact hroom hplate hcal hquiet hviews hmove hgreen
  obtain ⟨n₀,_,hS⟩ := hroom
  filter_upwards [eventually_ge_atTop (0:ℝ)] with C _
  intro θ hθ ht
  have hu : θ ≤ 1/100000000 := ht.trans (by norm_num)
  obtain ⟨r₁,hr₁⟩ := exists_nat_gt (2/θ)
  have hθr : 2 ≤ θ*r₁ := by rw [mul_comm]; exact ((div_lt_iff₀ hθ).mp hr₁).le
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp (hact.and ((hS r₁).and hplate))
  filter_upwards [hviews hθ hu,hmove hθ ht] with M hviews hmove
  obtain ⟨c,F,hc,hc',hf,hnear,hqo⟩ := hquiet hθ (by linarith only [ht]) M
  refine ⟨c,F,hc,hf,?_⟩
  intro n r
  filter_upwards [hqo,hgreen θ M hθ ht,hmove,hvol,
    hviews (2*n*r+1),hviews (2*n₀*r₁+1),hcov,hcal,eventually_ge_atTop A₀,
    view_prices W φ m B hnorm hh n r,view_prices W φ m B hnorm hh n₀ r₁,
    eighth_prices W φ m B J C θ M hB hnorm hh hβ family.profiles n₀ r₁,
    radiusIndependent_size W φ m B hnorm (by linarith only [hh]),
    inner_prices W φ m B hnorm (by linarith only [hh]) hjets hβ
      (by linarith only [crudePrice_history m]),
    Gauge.Shot.calibration_safe W φ m J R hβ h.half]
    with N hqo hgreen hmove hvol hv hv' hcov hcal hN hvp hvp' h8 hsize hinner hsafe
  intro A w s d i ha hl he hp hy hgood g hg' hq a b ha' hb' hA
  obtain ⟨hpulse,hsound,hprices⟩ := h₀' A (hN.trans d.fit.low)
  have hs : d.SafeCost := fun _ hi => hsafe hcov ha hl he d.room d.fit.high
    (d.radius_upper hi) (s.scheduled d.fit hβ hi) d.room.self_of_nhds
  have hcert : d.Certified := fun _ hi => hcal hcov d ha hl he hp hy hq hi
  refine d.trial_slots hqo h8 hsize hinner hθ ht hθr hc hc' hf hnear (hvp d) (hvp' d)
    (hv hcov) (hv' hcov) ha hl he hp hy hs hcert (hpulse d hp hy)
    (hsound d hp hy) (hprices d hp hy) g hg' hq ha' hb' hA ?_
  refine hmove hvol d hp hy hgood hs hcert (hpulse d hp hy) g hg' hq ha' hb' ?_
  intro hrows hpanel
  exact hgreen (2*n*r+1) (hv hcov) d ha hl he hp hy hs hcert hrows hpanel g hg' hq ha' hb'

end Board
end Gauge
end Critical.Shield.Method.Vary
