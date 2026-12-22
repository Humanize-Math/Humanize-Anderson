import PaperAlignment.CommonPanelGrids
import PaperAlignment.CommonSafeBoard
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeSupplyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1240000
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

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} (d : Board s (-A,x,0) N θ M)

open Room LinearFlow
open Tangent.Match

open Cubic.Feed (endPrice traceBudget)


open FreeSum
open Cubic.Feed (duoScale)

theorem SensorSetup.safe_raw_trial_path {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ β/32 ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ U : ℝ, 0 ≤ U ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 → ∀ᶠ M in atTop, ∀ D₀ > (0:ℝ),
    ∃ F : ℝ, 160 ≤ F ∧ ∀ C₀ ≥ (0:ℝ), ∀ᶠ H in atTop,
    ∀ f d₀ : ℝ, 0 < f → f ≤ c → F ≤ d₀ →
    ∀ᶠ N in atTop, ∀ {A σ r v u₀ : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic},
      SafeTrialSite s b r v N σ J R C₀ u₀ L →
      PairedReturn s b L r v σ N θ M D₀ J R C₀ f d₀ (endCharge C₀ R U) H hβ →
      ∀ (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
        d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) →
        p.good = d.room.self_of_nhds.safe (s.grid.firstFace (-β*A)) →
        d.FilteredAtEnd → p.MeasuredEnd →
        let Y := readingVelocity (Tangent.Radii.radius A A θ 0) (b r).2.1
          (arcDirection b r v (σ • L))
        let X := readingVelocity (Tangent.Radii.radius N A θ 0) (b r).2.1
          (arcDirection b r v (σ • L))
        (∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ N^(1/50:ℝ)*σ) ∧
        |d.physicalReadings.m 0 X| ≤ 4*(1+C₀)*σ := by
  obtain ⟨c,hc,hc',hf⟩ :=
    h.safe_scalar_path hcover hwidth hsc hB family hnorm hT hh hδ hβ hg (sensor_jets W φ m B)
  have hb := h.fluctuate_paired hcover hsc hB family hnorm hT hh hδ hβ hg
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [hf,hb,eventually_ge_atTop (0:ℝ)] with R hf hb hR
  filter_upwards [hf,hb,path_inputs W φ m family hB hT hβ hR] with J hf hb hw
  obtain ⟨U,hU,hf⟩ := hf
  refine ⟨U,hU,?_⟩
  intro θ hθ hθ'
  filter_upwards [hb θ hθ hθ',eventually_gt_atTop (0:ℝ)] with M hb hM
  intro D₀ hD₀
  obtain ⟨F,hF,hf⟩ := hf θ M hθ hθ'
  refine ⟨F,hF,?_⟩
  intro C₀ hC₀
  filter_upwards [hf C₀ hC₀] with H hf
  intro f d₀ hpf hfc hfd
  filter_upwards [hf f d₀ hpf hfc hfd,
    hb (max 1 Reading.charge) f d₀ (le_max_left _ _) (le_max_right _ _)
      hpf (hfc.trans hc') C₀ (endCharge C₀ R U) H hC₀,
    pair_thresholds (le_refl (1:ℝ)) hθ (hθ'.trans (by norm_num)) q.beta
      C₀ (endCharge C₀ R U) H J R,
    hw f hpf (hfc.trans hc') d₀ (by linarith only [hF,hfd]),
    eventually_ge_atTop |D₀|] with N hf hb hth hw hn
  intro A σ r v u₀ s b L site hr d p hd hp' hfil hmend Y X₀
  have ht := hn.trans site.lower
  have hline : d.SensorLine :=
    ⟨fun _ h' => d.room.self_of_nhds.rate_sensor h',
      fun l h' => d.room.self_of_nhds.contact_sensor h'.le (s.grid.arc_right l)⟩
  have hstep := hr d p hd hp' hfil hmend d.sensor_signals hline ht
  have hpath := hf d p d.sensor_signals hline ht site.interior site.safe site.size site.free
    (v:=v) (L:=L) site.positive site.unit site.mass site.slope site.terminal
  have hrow : PathInputs W φ m B J R f d₀ N A hβ →
      let e := arcDirection b r v (σ • L)
      let r₀ := Tangent.Radii.radius N A θ 0
      let X := readingVelocity r₀ (b r).2.1 e
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) (b r).2.1 e
      let S := N^(1/50:ℝ)
      ∀ a > σ,
        (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ S*a) →
        (∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ S*a) →
        d.room.self_of_nhds.PathProbes e r₀ N a f d₀ →
        ‖(σ/a) • L‖ ≤ 1 → cellMassSpeed A N J a b r → |a⁻¹*v| ≤ 800/Real.sqrt N →
        d.ActualRows p e a C₀ (endCharge C₀ R U) H → d.Fluctuations p e a := by
    intro hp e r₀ X Y S a ha hearly hlate hprobe hL hm hl hrows
    have he : a • ((σ/a) • L) = σ • L := by
      rw [smul_smul,mul_div_cancel₀ _ (site.positive.trans ha).ne']
    have hf' := hb d p hp site.interior site.safe site.free (site.positive.trans ha) hL hm hl
    rw [he] at hf'
    exact hf' hearly hlate hprobe hrows (hstep hp a ha.le hearly hlate hprobe hL hm hl hrows)
  obtain ⟨hprob,_,hlate,_⟩ := hpath hrow
  refine ⟨hlate,?_⟩
  have t := hth A d.fit.low
  have hw' := hw A d.fit.low
  have hg₀ := (hw'.scalar site.interior site.safe site.free d.fit).positive
  have hband := coupling_band d.fit site.safe
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg₀]
    have hu : 64 ≤ N := by linarith only [t.large,d.fit.high]
    nlinarith only [hband.2,mul_le_mul_of_nonneg_right hu (sq_nonneg (b r).2.1),
      sq_nonneg ((b r).2.1-1)]
  have he' : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  have hsp := jet_speed d.fit site.mass site.positive site.unit site.slope
    (t.mass.trans he') (t.large.trans he')
  let q₁ := s.strip_shot (show -A ≤ -β*A by
    linarith only [s.pos,mul_le_mul_of_nonneg_right d.small s.pos.le]) le_rfl
  have hmu := hprob.full_mass (y:=Real.log (Tangent.Radii.radius N A θ 0)) d.room d.fit t.regular d.small site.interior site.safe
    hw'.evidence site.positive hw'.moving t.wide hR t.height hC₀ site.terminal q₁ hw'.back
    site.free hg' hsp
  have hzero := Nat.zero_le (Tangent.Radii.count N A θ)
  have hz := axis_radius_range d.fit t.first d.small hzero
  simp only [physicalReadings,measurements,min_eq_left hzero]
  exact hmu (s.scheduled d.fit d.small hzero) hz.1 (hz.2.trans
    (by linarith only [mul_nonneg q.beta.le s.pos.le]))

theorem SensorSetup.safe_raw_trial_rates {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hv : ∀ᶠ N in atTop, RareVolume N) :
    ∀ᶠ R in atTop, SafeTrialTests W φ m B R hβ → SafeRawTrialRates W φ m B R := by
  obtain ⟨c,hc,hc',hf⟩ := h.safe_raw_trial_path hcover hwidth hsc hB family hnorm hT hh hδ hβ hg
  have ht := h.safe_trial_ceiling hcover hsc hB family hnorm hT hh hδ hβ hg
  filter_upwards [ht,hf] with R ht hf
  unfold SafeTrialTests SafeRawTrialRates
  intro htest
  filter_upwards [ht,hf,htest] with J ht hf htest
  intro θ hθ hu
  obtain ⟨U,hU,hf⟩ := hf
  filter_upwards [ht θ hθ hu,hf θ hθ hu,htest θ hθ hu] with M ht hf htest
  filter_upwards [ht,htest,eventually_gt_atTop (0:ℝ)] with S ht htest hS
  obtain ⟨F,hF,hf⟩ := hf S hS
  obtain ⟨H,hf⟩ := (hf 1 zero_le_one).exists
  filter_upwards [ht,htest,hf c F hc le_rfl le_rfl,hv] with A ht htest hf hv
  intro σ r v u₀ s b L site d p hd hp he hend
  have hz := hf site (ht hv site (htest site)) d p hd hp he hend
  norm_num only at hz
  exact hz

theorem SensorSetup.safe_raw_supply {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, SafeRawTrialRates W φ m B R := by
  filter_upwards [h.safe_trial_tests hcover hwidth hsc hB family hnorm hT hh hδ hβ hg,
    h.safe_raw_trial_rates hcover hwidth hsc hB family hnorm hT hh hδ hβ hg rare_volume] with R ht hr
  exact hr ht


#print axioms SensorSetup.safe_raw_supply
end Board
end Gauge
end Critical.Shield.Method.Vary
