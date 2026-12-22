import Critical.MeterTrialViews
import Critical.MeterTrialWindows
import PaperAlignment.FractionRelay

/-! Fixed-fraction version of MeterTrialViews and MeterTrialWindows.
The full-trajectory center condition is replaced by safety through exp(-A/100). -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fraction_meterTrialReadyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2400000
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

open TwoLoop.Return.Difference
open scoped ENNReal
local notation "PT" => UnitTorus × UnitTorus

open Shot.Backheat Room Even Alarm.OffBall

def FractionTrialViews (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N θ M : ℝ) (length : ℕ) : Prop :=
  ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
    ∀ {u₀ : ℕ}, s.FractionSafe w → ⌊A⌋₊ = u₀ → A = max N (u₀:ℝ) →
    w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
    ∀ {C a b : ℝ} (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64), |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
    let z := g.geometry d.fit hg hq
    let p := z.budget g.ready
    ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
      d.ActiveViews p z.size x X length ∧
      ∀ i, ∀ hi : i < p.J, ∀ y : PT, eLpNorm (d.transferJump hi X y) 128 (d.pointLaw (i+1)) ≤
        ENNReal.ofReal (jumpLimit N (d.request p z.size x X i))

theorem SensorSetup.fraction_trial_views {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∃ χ : ℝ, 0 < χ ∧
    ∀ (r D f : ℕ), 60 ≤ f → ∀ θ : ℝ, 0 < θ → θ ≤ 1/100000000 →
    f+2+2*(4*n)+3 ≤ D → pdepth θ (f+2+2*(4*n)) ≤ r → r+4 ≤ D →
    historyWidth (2*n*⌈2/θ⌉₊) ≤ f+2+2*(4*n) →
    slotOfferWidth θ n ⌈2/θ⌉₊ ≤ f+2+2*(4*n) →
    slotDepth θ n ⌈2/θ⌉₊ ≤ f+2+2*(4*n) →
    restartPower θ n ⌈2/θ⌉₊ (f+2+2*(4*n)) + 1 ≤ r → ∀ᶠ M in atTop, ∀ (length : ℕ), ∀ᶠ N in atTop,
      Covered W φ m B J R N → FractionTrialViews W φ m B J R N θ M length := by
  have hu : 25 ≤ u := by linarith only [h.large,historyExponent_nonneg m]
  obtain ⟨c₀,hc₀,hcol⟩ := uniform_128 W φ m B family.profiles
  have hs := stopped_survey W φ m hB family (by linarith only [hu] : 0 ≤ u)
    hcover h.spatial h.restart hT hh hδ hβ hg
  have ht := fraction_relaxed_callback W φ q hB m.H zero_lt_one K
    (m:=m) rfl h.width h.localized family h.base h.full h.half h.spatial hT hh hδ hβ hg
  have hv := fraction_adaptive_relaxed W φ m hB zero_lt_one K ((le_max_right _ _).trans h.width)
    h.localized family h.base h.full h.half h.spatial hT hh hδ hβ hg
    (sensor_identity W φ m B) (h.heated hB family hT hh hδ hβ hg) hcover
  have hx := fraction_relaxed_previous W φ q hB m.H zero_lt_one K (m:=m)
    rfl h.width h.localized family h.base h.full h.half h.spatial hT hh hδ hβ hg
  have hd := fraction_calibrated_all W φ m hB family h.base h.full h.half hT hh hδ hβ hg
  have hprev := fraction_relaxed_previous_at W φ q hB m.H zero_lt_one K (m:=m)
    rfl h.width h.localized family h.base h.full h.half h.spatial hT hh hδ hβ hg
  have hpulse := pulse_plates W φ m hB family K h.spatial hT hh hδ hβ hg
    (sensor_jets W φ m B) ((le_max_right _ _).trans h.width) h.localized
  let η := max 0 (frozenExponent q m.H K) + 26
  have hη₀ : 0 ≤ η := add_nonneg (le_max_left _ _) (by norm_num)
  have he₀ : historyExponent m+87 ≤ η := by
    unfold η
    linarith only [frozenExponent_history m K,le_max_right 0 (frozenExponent q m.H K)]
  obtain ⟨C₀,_,hwindow₀⟩ := (frozen_window W φ q.setup.pos B zero_lt_one K hη₀).choose_spec
    (q:=q) rfl (m:=m) ((le_max_left _ _).trans h.width) h.localized family
  have hwin := pulse_old W φ m hB K h.localized family hT hh hδ hβ hg (sensor_jets W φ m B)
    hcover he₀ ⟨C₀,hwindow₀⟩
  filter_upwards [hs,ht,hv,hd,hx,hprev,hpulse,hwin] with R h₁ h₂ h₆ h₇ hₐ hₚ hₘ hᵥ
  filter_upwards [h₁,h₂,h₆,h₇,hₐ,hₚ,hₘ,hᵥ] with J h₃ h₄ h₈ h₉ hjump hfront hb₀ hi₀
  obtain ⟨n,hn,χ,hχ,hv⟩ := h₃
  refine ⟨n,hn,χ,hχ,?_⟩
  intro r D f hf θ hθ hθ' hD hr' hD' hWidth hlag₁ hlag₂ hlag₃
  filter_upwards [eventually_ge_atTop (1:ℝ)] with M hM
  intro length
  have htilt : 2 ≤ θ*(⌈2/θ⌉₊ : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hθ).mp (Nat.le_ceil _)
  have hu₈ := measured_stopped W φ m B c₀ θ (sensor_jets W φ m B) hχ htilt hr' hWidth
  have hη : 0 < Tangent.Even.offsetGain χ/8 := div_pos (Tangent.Even.offset_pos hχ) (by norm_num)
  let o := r+2*n*⌈2/θ⌉₊+2
  obtain ⟨L,hL⟩ := eventually_atTop.1 (hv f)
  obtain ⟨L',hL'⟩ := eventually_atTop.1 (hb₀ hη)
  filter_upwards [h₄ hχ r D f n (by omega) θ M hD hr',h₈ hχ r D hD' θ M,h₉,eventually_ge_atTop L,
    Shot.fraction_calibration W φ m J R hβ h.half,
    stopped_prior W φ m B h.localized (sensor_jets W φ m B) θ,
    hcol,hu₈,hjump hχ r D f n length (by omega) θ M hD hr',fraction_prior_adaptive W φ m hh hβ h.half J R M θ,
    hi₀ M θ n ⌈2/θ⌉₊ htilt f,eventually_ge_atTop L',active_rotated W φ m B K h.localized hh r n ⌈2/θ⌉₊ θ M c₀ hχ,
    rotated_measured W φ m hB family.profiles r n ⌈2/θ⌉₊ θ M c₀ hχ,
    hfront hχ r D f n o (by omega) θ M hη hD hr'] with N h₅ hslices hcal hl hsafe hstop hscale hmeasured hslot hprior hwindow hl' hactive hrotate hnext
  intro hcov A s w d u₀ ha hb he hw hy C a b g hg' hq ha' hb' z p x X
  have hsc : d.SafeCost := fun _ hi => hsafe hcov ha hb he d.room d.fit.high
    (d.radius_upper hi) (s.scheduled d.fit hβ hi) d.room.self_of_nhds
  have hw₀ : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hw.1
  have hw₁ : ‖w.2.1.2.1‖ ≤ 1 := (matched_bounds g hg' hq ha' hb' d.fit.low).2.2
  have hcert : d.Certified := fun i hi => hcal hcov d ha hb he hw hy hq hi
  have hprice : d.PulsePrices (frozenExponent q m.H K) (offsetGain χ/8) :=
    hL' A (hl'.trans d.fit.low) d hw hy
  let E (i : ℕ) := d.room.self_of_nhds.frozenCloud (level s N θ (i+1)) n (f+2+2*(4*n))
  let T (i : ℕ) := ∀ hi : i < Tangent.Radii.count N A θ,
    d.Relaxed hi X r D f n u (d.request p z.size x X i) χ (E i)
  have ht : ∀ i, i < Tangent.Radii.count N A θ → T i := by
    refine d.guard_induction (x:=x) (X:=X) (p:=p) (ε:=z.size) (r:=o) (χ:=χ) T ?_
    intro i hi hguards
    obtain ⟨hs₀,hsp⟩ := hL A (hl.trans d.fit.low) d d.sensor_signals hw hy (k:=i+1) hi
    have hsc' := hscale d hsc hw₀ g hg' hq ha' hb' x hi.le
    have har : d.RotatedSlices hi X r f n ⌈2/θ⌉₊ u (d.request p z.size x X i) χ (E i) := by
      refine hactive d d.sensor_signals hw hi hsc hcert hprice g hg' hq ha' hb' x hsc'
        (by omega : 5 ≤ f) ?_
      intro _ l hℓ hgap
      have hline : d.SensorLine := ⟨fun _ hl => d.room.self_of_nhds.rate_sensor hl,
        fun l hl => d.room.self_of_nhds.contact_sensor hl.le (s.grid.arc_right l)⟩
      exact hwindow d d.sensor_signals hline hw hy g hg' hq ha' hb' x hi hℓ hgap hlag₁ hlag₂
        hlag₃ (by linarith only [h.large]) (by linarith only [frozenExponent_history m K]) hs₀
    have hme := hrotate d d.sensor_signals hw hi hsc (fun k _ hk => hcert k hk) g hg' hq
      ha' hb' x hsc' hguards (by omega : 5 ≤ f) har
    have hstopped := hmeasured d d.sensor_signals g hg' hq hi hs₀ x X rfl hsc' hme
    have hpassed := hstop d d.sensor_signals hw hw₁ (D:=D) hi hf h.large' hχ hs₀.measurable hsp hstopped
    have had := hprior hcov d ha hb he hw g hg' hq ha' hb' x hi
      (by linarith only [h.large] : historyExponent m+61 ≤ u) hpassed
    have hrel := hslices hcov d ha hb he hw hy g hg' hq ha' hb' x hi hu had
    refine ⟨fun _ => hrel,hnext hcov d ha hb he hw hy g hg' hq ha' hb' x hi
      (by linarith only [hu] : 24 ≤ u) hs₀ ?_ hrel⟩
    intro u₁ h₁ i' hi'
    exact h₁.stage_eq (hi'.le.trans (s.scheduled d.fit d.small hi).bound)
  have hjumps (i : ℕ) (hi : i < Tangent.Radii.count N A θ) (y : PT) :
      eLpNorm (d.transferJump hi X y) 128 (d.pointLaw (i+1)) ≤
        ENNReal.ofReal (jumpLimit N (d.request p z.size x X i)) := by
    rw [d.transferJump_eq hi g]
    obtain ⟨hs₀,_⟩ := hL A (hl.trans d.fit.low) d d.sensor_signals hw hy (k:=i+1) hi
    refine h₅ hcov d ha hb he hw hy g hg' hq ha' hb' x hi (by linarith only [hu]) hs₀ ?_ (ht i hi hi) y
    intro u₁ h₁ i' hi'
    exact h₁.stage_eq (hi'.le.trans (s.scheduled d.fit d.small hi).bound)
  refine ⟨?_,hjumps⟩
  intro j hj l hl'₁ i hi hi'
  obtain ⟨hs',_⟩ := hL A (hl.trans d.fit.low) d d.sensor_signals hw hy (k:=j+1) hj
  exact hslot hcov d ha hb he hw hy g hg' hq ha' hb' x hj
    (by linarith only [hu] : 24 ≤ u) hs'
    (fun h => (sensor_jets W φ m B h (s.scheduled d.fit d.small hj).bound).1)
    (ht j hj hj) l hl'₁ i hi hi'

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fraction_meterTrialWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2400000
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

open TwoLoop.Return.Difference
open scoped ENNReal
local notation "PT" => UnitTorus × UnitTorus

theorem SensorSetup.fraction_trial_windows {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/100000000 →
    ∀ᶠ M in atTop, ∀ length : ℕ, ∀ᶠ N in atTop,
      Covered W φ m B J R N → FractionTrialViews W φ m B J R N θ M length := by
  filter_upwards [h.fraction_trial_views hcover hB family hT hh hδ hβ hg] with R hr
  filter_upwards [hr] with J hj
  obtain ⟨n,_,χ,_,hp⟩ := hj
  intro θ ht hθ
  let b₀ := ⌈2/θ⌉₊
  let f := 60+historyWidth (2*n*b₀)+slotOfferWidth θ n b₀+slotDepth θ n b₀
  let width := f+2+2*(4*n)
  let r := pdepth θ width + restartPower θ n b₀ width + 1
  let D := width+r+7
  exact hp r D f (by unfold f; omega) θ ht hθ
    (by unfold D width; omega) (by unfold r width; omega) (by unfold D; omega)
    (by unfold f b₀; omega) (by unfold f b₀; omega) (by unfold f b₀; omega)
    (by unfold r width b₀; omega)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
