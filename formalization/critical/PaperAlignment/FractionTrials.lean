import Critical.TransitTrialGreenSupply
import Critical.MeterTrialSolution
import PaperAlignment.FractionSlots

/-! Fixed-fraction version of TransitTrialGreenSupply and MeterTrialSolution.
The full-trajectory center condition is replaced by safety through exp(-A/100). -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fraction_trialGreenSupplyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1560000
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

open Cubic.Feed (duoScale)
open Tangent.Origin
open Shot.Backheat Room Even.Pieces

def FractionTrialGreen (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N θ M : ℝ) (length : ℕ) : Prop :=
  FractionTrialViews W φ m B J R N θ M length →
  ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
    ∀ {u₀ : ℕ}, s.FractionSafe w → ⌊A⌋₊ = u₀ → A = max N (u₀:ℝ) →
    w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
    d.SafeCost → d.Certified →
    (∀ k, ∀ hk : k ≤ Tangent.Radii.count N A θ, d.RowSource hk 3) →
    (∀ j, ∀ hj : j < Tangent.Radii.count N A θ, d.RowPanel hj) →
    ∀ {C a b : ℝ} (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64), |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
    let z := g.geometry d.fit hg hq
    let p := z.budget g.ready
    ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
      ∀ i, ∀ hi : i < p.J,
        let H := d.request p z.size x X i
        forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≠ 0 → 0 < H →
        d.GreenReadings X i H (greenChoice q).κ ∧
        ∀ y : PT, eLpNorm (d.transferError hi X y) 128 (d.pointLaw (i+1)) ≤
          ENNReal.ofReal (reserve N H)

theorem SensorSetup.fraction_trial_green {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ N in atTop, ∀ length : ℕ, FractionTrialGreen W φ m B J R N θ M length := by
  have hn := historyExponent_nonneg m
  have hc : 0 ≤ frozenExponent q m.H K+1 := by linarith only [slot_exponent m K]
  have hu : 0 ≤ u := by linarith only [h.large,hn]
  obtain ⟨c₀,hc₀,hscale⟩ := uniform_128 W φ m B family.profiles
  have hp := green_components W φ m hB family hc hu h.motion h.restart hT hh hδ hβ hg hc₀.le
  have ho := trial_observed W φ m hB family family.profiles
    (ζ₀:=plateDepth (frozenExponent q m.H K)) h.spatial hT hh hδ hβ hg
  have hv := stopped_survey W φ m hB family hu hcover h.spatial h.restart hT hh hδ hβ hg
  have hw := h.trial_checks hcover hB family hT hh hδ hβ hg hd
  let L₁ := frozenExponent q m.H K+100
  have hl₁ : 10 ≤ L₁ := by unfold L₁; linarith only [frozenExponent_nonneg m K]
  have hζ : 256*((L₁+14)+2)+1 ≤ 8*(plateDepth (frozenExponent q m.H K)).val := by
    have hm : 256*(frozenExponent q m.H K+12) ≤ (plateDepth (frozenExponent q m.H K)).val :=
      le_max_right _ _
    unfold L₁
    linarith only [hm,frozenExponent_history m K,historyExponent_nonneg m]
  have hu : 256*((L₁+14)+2)+1 ≤ 256*((u+1)+2) := by
    unfold L₁
    linarith only [h.large']
  filter_upwards [hp,ho,hv,hw] with R hp ho hv hw
  filter_upwards [hp,ho,hv,hw] with J hp ho hv hw
  intro θ M hθ ht
  obtain ⟨n,_,χ,hχ,hv⟩ := hv
  obtain ⟨r,o,hw⟩ := hw θ M hθ
  let D := 4*(r+2)+3
  obtain ⟨A₀,he⟩ := eventually_atTop.1 (((eventual_margin θ D 1).and green_exponent).and (hv 1))
  filter_upwards [hp,ho hχ (overhead θ D + (r+13)) o θ M,hw,hscale, retention W φ m B hh,
    sharp_green_moments W φ m B hh (by decide : 0 < (128:ℕ)),count_length θ,
    eventually_ge_atTop |M|, eventually_ge_atTop A₀,
    Tangent.Origin.grows.eventually (eventually_ge_atTop (10:ℝ))]
    with N hp ho hw₀ hscale hret hY hlen hM he₀ h₂
  intro length hview A s w d u₀ hact hfloor heq hP hS hs hc hrows hpanel C a b hr hg hq
    ha hb z p x X i hi H hx hH
  have hsig := d.sensor_signals
  have hline : d.SensorLine := ⟨fun _ h' => d.room.self_of_nhds.rate_sensor h',
    fun l h' => d.room.self_of_nhds.contact_sensor h'.le (s.grid.arc_right l)⟩
  have hlevel : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP.1
  have hw : ‖w.2.1.2.1‖ ≤ 1 := (matched_bounds hr hg hq ha hb d.fit.low).2.2
  have hvel := d.trial_request hr hg hq ha hb x hi.le
  have hret := hret d hlevel hw
  have hscale := hscale d hs hlevel hr hg hq ha hb x hi.le
  obtain ⟨⟨hprice,hsmall⟩,hsur⟩ := he A (he₀.trans d.fit.low)
  have hrep := (hsur d hsig hP hS (k:=i+1) hi).1
  obtain ⟨hl',hu'⟩ := green_radii d.fit hr ht hi
  have hrad := (le_mul_of_one_le_left (d.fit.pos hi.le).le (by norm_num : (1:ℝ) ≤ 2)).trans hl'
  apply hp d hP hS hr hH.le hi hl' hu' hscale
  refine ho d hP hS hi hrad hu' hsig hrep.cells hu hζ hs hc hr hg hq ha hb x hx hH.le ?_ ?_ ?_
  · exact d.trial_green_slot hi hP hr hret hs hc
      ((Nat.cast_le.mpr (show i+1 ≤ Tangent.Radii.count N A θ from hi)).trans (hlen d.fit))
      (hM.trans d.fit.low) hl₁ hprice hsmall hH.le hvel
      (fun _ hl hk => d.nearby_charge hr hg hq x X hi.le hl hk) hrep
      (by linarith only [frozenExponent_history m K])
      (hw₀ d hsig hline hP hS hw hr hs hrows hi _ hg hq ha hb x)
      (hY d hlevel hw X hvel)
  · have hD : d.physicalReadings.D i X ≤ H := by
      simpa only [pow_zero,one_mul] using d.nearby_charge hr hg hq x X hi.le (r:=0)
        (k:=i) (by omega) le_rfl
    intro p
    exact (hpanel i hi (hc _ hi.le) hret hs hH.le hD hvel p).mono
      (mul_le_mul_of_nonneg_right h₂ hH.le)
  · intro y
    have hj := (hview d hact hfloor heq hP hS hr hg hq ha hb x).2 i hi y
    refine hj.trans (ENNReal.ofReal_le_ofReal ?_)
    have hn' : N⁻¹ ≤ N^(-1/5:ℝ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le d.fit.positive.le (by norm_num)
    change N⁻¹*H/8 ≤ N^(-1/5:ℝ)*H/2
    linarith only [mul_le_mul_of_nonneg_right hn' hH.le,
      mul_nonneg (Real.rpow_nonneg (zero_le_one.trans d.fit.positive.le) (-1/5:ℝ)) hH.le]

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fraction_meterTrialSolutionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem SensorSetup.fraction_trial_lines {u : ℝ} (h : SensorSetup W φ m B K u)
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
      FractionTrialLines W φ m B J R N C θ M n r c F := by
  have hcov := Gauge.covered family hh hB h.base hδ hβ hT hg hsc
  have hact := pulse_activity W φ m hB family hT hh hδ hβ hg
  have hroom := sound_room W φ m hB family le_rfl h.earlier hT hh hδ hβ hg
  have hjets : DecisionJets W φ m B := sensor_jets W φ m B
  have hwidth : SensorLayout W φ m B :=
    ⟨K,(le_max_right _ _).trans h.width,h.localized⟩
  have hplate := plate_prices W φ m hB family le_rfl h.deep hT hh hδ hβ hg hjets hwidth
  have hcal := fraction_calibrated_all W φ m hB family h.base h.full h.half hT hh hδ hβ hg
  have hsup : PulseSupply W φ m B K := mid_power W φ m hB family K
    h.spatial_plus hT hh hδ hβ hg hjets ((le_max_right _ _).trans h.width) h.localized
  have hquiet := hsup.quiet hB family.profiles h.localized hh
  have hviews := h.fraction_trial_windows hcover hB family hT hh hδ hβ hg
  have hmove := h.trial_movement hcover hB family hT hh hδ hβ hg
  have hgreen := h.fraction_trial_green hcover hB family hT hh hδ hβ hg hjets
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
    Gauge.Shot.fraction_calibration W φ m J R hβ h.half]
    with N hqo hgreen hmove hvol hv hv' hcov hcal hN hvp hvp' h8 hsize hinner hsafe
  intro A w s d i ha hl he hp hy hgood g hg' hq a b ha' hb' hA
  obtain ⟨hpulse,hsound,hprices⟩ := h₀' A (hN.trans d.fit.low)
  have hs : d.SafeCost := fun _ hi => hsafe hcov ha hl he d.room d.fit.high
    (d.radius_upper hi) (s.scheduled d.fit hβ hi) d.room.self_of_nhds
  have hcert : d.Certified := fun _ hi => hcal hcov d ha hl he hp hy hq hi
  refine d.fraction_trial_slots hqo h8 hsize hinner hθ ht hθr hc hc' hf hnear (hvp d) (hvp' d)
    (hv hcov) (hv' hcov) ha hl he hp hy hs hcert (hpulse d hp hy)
    (hsound d hp hy) (hprices d hp hy) g hg' hq ha' hb' hA ?_
  refine hmove hvol d hp hy hgood hs hcert (hpulse d hp hy) g hg' hq ha' hb' ?_
  intro hrows hpanel
  exact hgreen (2*n*r+1) (hv hcov) d ha hl he hp hy hs hcert hrows hpanel g hg' hq ha' hb'

end Board
end Gauge
end Critical.Shield.Method.Vary
end
