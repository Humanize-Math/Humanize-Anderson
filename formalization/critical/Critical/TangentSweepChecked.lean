import Critical.TangentSweepValid
import Critical.MeterTrialViews
import Critical.TangentSlotFee
import Critical.TangentFlowSpaceActivation

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepCheckedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1150000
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


open Alarm.OffBall Room Slice

theorem SensorSetup.sweep_checked {u : ℝ} (hset : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hB : 0 < B) (family : Alarm.Family m) (hnorm : Collar.normalized m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β/2)
    (hβ : β ≤ 1/100000000) (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hhalf : ∀ᶠ M in atTop, Nonempty (Gauge W φ m.half B M))
    (hquarter : ∀ᶠ M in atTop, Nonempty (Gauge W φ m.half.half B M))
    (hscreen : Screens W φ m 2 B (crudePrice m+13))
    {H : ℝ}
    (h₁ : HeatSource W φ m B H) (h₂ : HeatSource W φ m.half B H)
    (h₃ : HeatSource W φ m.half.half B H)
    (hc₁ : Clipping W φ (64*(sweepDepth m).val) B)
    (hc₂ : Clipping W φ (64*(sweepDepth m.half).val) B)
    (hc₃ : Clipping W φ (64*(sweepDepth m.half.half).val) B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n₀ : ℕ, 0 < n₀ ∧
    ∀ᶠ C in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ c₀ F : ℝ, 0 < c₀ → 0 ≤ F →
    ∀ r₀ : ℕ, 2 ≤ θ*r₀ → ∀ᶠ N in atTop,
    ∀ {A : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      ∀ {i : ℕ}, ActiveCenter W φ m B J R N i w → ⌊A⌋₊ = i → A = max N (i:ℝ) →
      w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
      ∀ {a b : ℝ}, let g := w.2.1.2.1
      Matched (d.physicalReadings.m 0) (d.physicalReadings.b 0) C
        (leading w.2.1) N g a b →
      |a| ≤ 2*C*(Tangent.Radii.amplitude N A θ (-w.1) g)^2 →
      d.SlotTrials n₀ r₀ h hg hq a b c₀ F →
      ∀ ρ : State, let X := Tangent.Match.trial a b g (1,ρ)
      let P := s.scheduled d.fit d.small (le_refl (Tangent.Radii.count N A θ))
      let F := P.spectrum d.room.self_of_nhds d.room (Tangent.Radii.radius N A θ 0) X
      F 0 = 0 →
      P.varianceRow d.room.self_of_nhds d.room (Tangent.Radii.radius N A θ 0) X = 0 →
      Tangent.Match.project F = 0 →
      ∀ {K₀ K₁ K₂ : ℝ}, d.SweepHandoff i J R C X K₀ K₁ K₂ := by
  have hδ₁ : q.δ ≤ β := by linarith only [hδ,q.beta]
  let c := historyExponent m + 60
  have hc : 0 ≤ c := by unfold c; linarith only [historyExponent_nonneg m]
  have hclip : Clipping W φ (256*(c+100)+10) B := by
    obtain ⟨T,ht⟩ := hset.restart
    refine ⟨T,fun i hi hg => (ht i hi hg).trans (Real.exp_le_exp.mpr ?_)⟩
    exact mul_le_mul_of_nonneg_right (by unfold c; linarith only [hset.large]) i.length_pos.le
  have hmain := hset.sweep_valid hB family hnorm hT hh hδ hβ hgauge hhalf hquarter hscreen
    hc hclip h₁ h₂ h₃ hc₁ hc₂ hc₃
  have hviews := hset.trial_views hcover hB family hT hh hδ₁ hβ hgauge
  have hplates := pulse_plates W φ m hB family K hset.spatial hT hh hδ₁ hβ hgauge
    (sensor_jets W φ m B) ((le_max_right _ _).trans hset.width) hset.localized
  have hact := pulse_activity W φ m hB family hT hh hδ₁ hβ hgauge
  have hcov := covered family hh hB hset.base hδ₁ hβ hT hgauge hscreen
  have hcert := calibrated_all W φ m hB family hset.base hset.full hset.half hT hh hδ₁ hβ hgauge
  filter_upwards [hmain,hviews,hplates,hact,hcov,hcert] with R hm hv hp ha hc hv'
  filter_upwards [hm,hv,hp,ha,hc,hv'] with J hm hv hp ha hc hv'
  obtain ⟨n,n₀,_,hn₀,hc'⟩ := hm
  obtain ⟨n₁,_,χ,_,hvv⟩ := hv
  have hη : 0 < Tangent.Even.offsetGain 1/8 :=
    div_pos (Tangent.Even.offset_pos zero_lt_one) (by norm_num)
  obtain ⟨A₀,hA⟩ := eventually_atTop.mp (ha.and (hp hη))
  refine ⟨n₀,hn₀,?_⟩
  filter_upwards [hc'] with C hC
  intro θ ht hθ
  let b₀ := ⌈2/θ⌉₊
  let f := 60+historyWidth (2*n₁*b₀)+slotOfferWidth θ n₁ b₀+slotDepth θ n₁ b₀
  let width := f+2+2*(4*n₁)
  let r := pdepth θ width + restartPower θ n₁ b₀ width + 1
  let D := width+r+7
  have hv := hvv r D f (by unfold f; omega) θ ht (by linarith only [hθ])
    (by unfold D width; omega) (by unfold r width; omega) (by unfold D; omega)
    (by unfold f b₀; omega) (by unfold f b₀; omega) (by unfold f b₀; omega)
    (by unfold r width b₀; omega)
  filter_upwards [hv] with M hv
  intro c₀ F hc₀ hF r₀ hr₀
  filter_upwards [hC θ M c₀ F hθ hc₀ hF r₀ r₀ hr₀ hr₀,hv (2*(n+1)*r₀+1),
    eventually_ge_atTop A₀,hc,hv',Shot.calibration_safe W φ m J R hβ hset.half,
    slot_unit_128 W φ m B hnorm (by linarith only [hh])] with N hN hviews hL hcov hcert hsafe hscale
  intro A w s d i ha hl he hw hy h hg hq a b g hmatch ham hslots ρ X p₀ F₀
    hmean hvar hproj K₀ K₁ K₂
  have hs : d.SafeCost := fun _ hi => hsafe hcov ha hl he d.room d.fit.high
    (d.radius_upper hi) (s.scheduled d.fit d.small hi) d.room.self_of_nhds
  have hcal : d.Certified := fun _ hi => hcert hcov d ha hl he hw hy hq hi
  obtain ⟨hact,hprice⟩ := hA A (hL.trans d.fit.low)
  have hview := (hviews hcov d ha hl he hw hy h hg hq hmatch.small hmatch.slope (1,ρ)).1
  exact hN d d.sensor_signals hs hcal (hact d hw hy) hw hy h hg hq hmatch ham hslots ρ
    hmean hvar hproj hview (fun _ hk => hscale d hs (by linarith only [s.pos,hw.1])
      h hg hq hmatch.small hmatch.slope (1,ρ) hk) (hprice d hw hy) hl

end Board
end Gauge
end Critical.Shield.Method.Vary
