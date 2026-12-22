import Critical.TangentSweepGrid
import Critical.AnnulusFreeRareLimit
import PaperAlignment.FractionTrials
import PaperAlignment.FractionRoom
import PaperAlignment.FractionSolve

/-! A measured trial for every point of the *closed* strip.
No cap is used at any radius larger than exp(-N/100). -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fractionBoardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2150000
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
open Tangent.Match
open Alarm.Selection

open TwoLoop.Return.Difference


def FixedFraction (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ M : ℝ) : Prop :=
  Nonempty (Gauge W φ m B N) ∧ ∀ (s : Gauge W φ m B N) (w : Input), w ∈ Plate β J N →
    Through (s.rolling (-w.1) w.2.1) P (-N/100) (2*R) →
    s.FractionSafe w ∧ ∃ d : Board s w N θ M, d.PreparedTrial C

def FullFractions (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ C in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, FixedFraction W φ m B J R N C θ M

theorem SensorSetup.full_fractions {u : ℝ} (hset : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hB : 0 < B) (family : Alarm.Family m) (hnorm : Collar.normalized m)
    (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hscreen : Screens W φ m 2 B (crudePrice m+13)) : FullFractions W φ m B := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨C₀,h₀⟩ := eventually_atTop.mp (Tangent.Origin.window φ)
  have hc := Gauge.covered family hh hB hset.base hδ hβ hT hgauge hscreen
  have h₂ := (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id).const_mul_atTop
    (by norm_num : (0:ℝ) < 2)
  have ha := pulse_activity W φ m hB family hT hh hδ hβ hgauge
  have hcal := fraction_calibrated_all W φ m hB family hset.base hset.full hset.half hT hh hδ hβ hgauge
  have hs := strong_safe family hh hB hset.half hδ hβ hT hgauge hscreen
  have ht := hset.sweep_trials hB family hnorm hT hh hδ hβ hgauge hscreen
  have hl := hset.fraction_trial_lines hcover hB family hnorm hT hh hδ hβ hgauge hscreen
    Tangent.FreeSum.rare_volume
  filter_upwards [hc,h₂.eventually hc,ha,hcal,hs,ht,hl] with R hc hc' ha hcal hs ht hl
  filter_upwards [hc,h₂.eventually hc',ha,hcal,hs,ht,hl,eventually_gt_atTop (0:ℝ)]
    with J hc hc' ha hcal hs ht hl hj
  obtain ⟨n,_,ht⟩ := ht
  filter_upwards [ht,hl,eventually_ge_atTop C₀,eventually_ge_atTop (24:ℝ)] with C ht hl hC₀ hC
  have hc₁ : 1 ≤ C := by linarith only [hC]
  have hroot := first_roots W φ m J hβ hc₁ (h₀ C hC₀ J) hs family.profiles
  intro θ hθ hθ'
  let r := ⌈2/θ⌉₊
  have hr : 2 ≤ θ*r := by rw [mul_comm];exact (div_le_iff₀ hθ).mp (Nat.le_ceil _)
  filter_upwards [hl θ hθ hθ',eventually_gt_atTop (0:ℝ)] with M hl hM
  obtain ⟨c,F,hc₀,hF,hl⟩ := hl
  filter_upwards [hl n r,ht θ M c F hθ' hc₀ hF r hr,hcal,hc,hc',ha,hroot,
      NearSite.plate_room W φ m B J hgauge hj, fraction_safe W φ m J R hβ hset.half,
      Tangent.Radii.prepared hθ hM,regime (zero_le_one.trans hc₁) hθ (by linarith only [hθ']),
      Tangent.Radii.fits hθ (by linarith only [hθ']),eventually_gt_atTop (0:ℝ)]
    with N hl ht hcal hc hc' ha hroot hroom hsafe hgrid h hfit hN
  refine ⟨hc.grids N le_rfl,?_⟩
  intro s w hp hy
  have hw := hroom hp s
  have hs : s.FractionSafe w := by
    intro y hy' p h
    exact hsafe hc' le_rfl hw hp hy hy' p h
  let p := hfit (A:=N) le_rfl (by linarith only [hN])
  let d := Board.create p hβ hw (hgrid p) (show MeasurableSet (Set.univ : Set (ℕ → Ω)) from MeasurableSet.univ)
  obtain ⟨hg,hq⟩ := Plate.coupling hp hN le_rfl
  have he : N = max N (⌊N⌋₊:ℝ) := (max_eq_left (Nat.floor_le hN.le)).symm
  have hgood : d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N N θ)) := by
    exact (create_good_of_monotone p hβ hw (hgrid p) MeasurableSet.univ
      (fun i hi => d.level_le le_rfl hi h)).trans (Set.inter_univ _)
  have hcost : d.SafeCost := fun _ hi => hs (d.radius_upper hi)
    (s.scheduled d.fit hβ hi) d.room.self_of_nhds
  have hcert : d.Certified := fun _ hi => hcal hc d hs rfl he hp hy hq hi
  let e := d.price d.cumulant d.fourth
  obtain ⟨a,b,hf,hb,_,_⟩ := hroot s hw hp hy h p hg hq e
  have hslots := hl d hs rfl he hp hy hgood h hg hq hf.small hf.slope hb
  exact ⟨hs,d,h,hg,hq,a,b,hf,ht d hcost hcert (ha d hp hy) hp hy h hg hq hf hb hslots⟩

#print axioms SensorSetup.full_fractions
end Board
end Gauge
end Critical.Shield.Method.Vary
