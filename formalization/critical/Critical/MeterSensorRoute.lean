import Critical.AnnulusFreePermitted
import Critical.SpatialRestartRelayRead
import Critical.TangentQuarticSlope
import Critical.AnnulusFreePrevious
import Critical.TangentSlotStopped
import Critical.TangentSlotMeasured
import Critical.MeterSensorCoarse
import Critical.MeterSensorEighth
import Critical.SpatialRestartOld
import Critical.TangentSlotPulseFinish
import Critical.TangentSlotPulsePlate
import Critical.SpatialWindowPrevious
import Critical.AnnulusEvenUniform
import Critical.MeterSensorSignals
import Critical.AnnulusFreeCheckedArcs
import Critical.TangentSlotNearCombined
import Critical.SpatialWindowCallback
import Critical.MeterSensorHistory
import Critical.SpatialRestartPrior
import Critical.MeterSensorJump
import Critical.TransitSlotTests
import Critical.TangentSlotViews

/-! The transfer jump is supplied by the surveyed masks and the local
restart prices. The remaining two bounds concern the free flow and the
Green operator on a smooth interval. -/

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance meterSensorRouteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def SourceTrials (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (a b c F : ℝ) : Prop :=
  let z := h.geometry d.fit hg hq
  let p := z.budget h.ready
  ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
    ∀ j, ∀ hj : j < p.J, let H := d.request p z.size x X j
      d.LocalTests X hj p.g H c F ∧ d.CheckedArcs X j p.g H

def Offers (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N θ M : ℝ) (q₀ q₁ : ℕ) : Prop :=
  ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
    ∀ {u₀ : ℕ}, ActiveCenter W φ m B J R N u₀ w → ⌊A⌋₊ = u₀ → A = max N (u₀:ℝ) →
    w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
    d.FilteredAtEnd → ∀ {C a b c F : ℝ} (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64), |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
    d.SourceTrials g hg hq a b c F → d.SlotTrials q₀ q₁ g hg hq a b c F

open Shot.Backheat Room Even Alarm.OffBall

theorem SensorSetup.offers {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hB : 0 < B) (family : Alarm.Family m) (hnorm : Collar.normalized m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∃ χ : ℝ, 0 < χ ∧
    ∀ (r D f : ℕ), 60 ≤ f → ∀ θ : ℝ, 0 < θ → θ ≤ 1/100000000 →
    f+2+2*(4*n)+3 ≤ D → pdepth θ (f+2+2*(4*n)) ≤ r → r+4 ≤ D →
    historyWidth (2*n*⌈2/θ⌉₊) ≤ f+2+2*(4*n) →
    slotOfferWidth θ n ⌈2/θ⌉₊ ≤ f+2+2*(4*n) →
    slotDepth θ n ⌈2/θ⌉₊ ≤ f+2+2*(4*n) →
    restartPower θ n ⌈2/θ⌉₊ (f+2+2*(4*n)) + 1 ≤ r → ∀ᶠ M in atTop, ∀ (q₀ q₁ : ℕ), ∀ᶠ N in atTop,
      Covered W φ m B J R N → Offers W φ m B J R N θ M q₀ q₁ := by
  have hu : 25 ≤ u := by linarith only [h.large,historyExponent_nonneg m]
  obtain ⟨c₀,hc₀,hcol⟩ := uniform_128 W φ m B family.profiles
  have hgreen := green_components W φ m hB family (add_nonneg (frozenExponent_nonneg m K) zero_le_one)
    (by linarith only [hu] : 0 ≤ u) h.motion h.restart hT hh hδ hβ hg hc₀.le
  have hslope := mid_power W φ m hB family K h.spatial_plus hT hh hδ hβ hg
    (sensor_jets W φ m B) ((le_max_right _ _).trans h.width) h.localized
  have ha₁ := pulse_activity W φ m hB family hT hh hδ hβ hg
  have hs := stopped_survey W φ m hB family (by linarith only [hu] : 0 ≤ u)
    hcover h.spatial h.restart hT hh hδ hβ hg
  have ht := relaxed_callback W φ q hB m.H zero_lt_one K
    (m:=m) rfl h.width h.localized family h.base h.full h.half h.spatial hT hh hδ hβ hg
  have hv := adaptive_relaxed W φ m hB zero_lt_one K ((le_max_right _ _).trans h.width)
    h.localized family h.base h.full h.half h.spatial hT hh hδ hβ hg
    (sensor_identity W φ m B) (h.heated hB family hT hh hδ hβ hg) hcover
  have hx := relaxed_views W φ q hB m.H zero_lt_one K (m:=m)
    rfl h.width h.localized family h.base h.full h.half h.spatial hT hh hδ hβ hg
    hnorm (sensor_jets W φ m B)
  have hd := calibrated_all W φ m hB family h.base h.full h.half hT hh hδ hβ hg
  have hprev := relaxed_previous_at W φ q hB m.H zero_lt_one K (m:=m)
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
  filter_upwards [hs,ht,hv,hd,hx,hprev,hpulse,hwin,hgreen,hslope,ha₁] with R h₁ h₂ h₆ h₇ hₐ hₚ hₘ hᵥ hgreen₁ hₛ hₐ₁
  filter_upwards [h₁,h₂,h₆,h₇,hₐ,hₚ,hₘ,hᵥ,hgreen₁,hₛ,hₐ₁] with J h₃ h₄ h₈ h₉ hjump hfront hb₀ hi₀ hgreen₂ hslope₀ ha₂
  obtain ⟨n,hn,χ,hχ,hv⟩ := h₃
  refine ⟨n,hn,χ,hχ,?_⟩
  intro r D f hf θ hθ hθ' hD hr' hD' hWidth hlag₁ hlag₂ hlag₃
  filter_upwards [relay_read W φ m hB family.profiles K h.localized hh c₀ hθ,
    eventually_ge_atTop (1:ℝ)] with M hrelay hM
  intro q₀ q₁
  obtain ⟨L₁,hL₁⟩ := eventually_atTop.1 ((hslope₀ hθ hθ').and ha₂)
  have htilt : 2 ≤ θ*(⌈2/θ⌉₊ : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hθ).mp (Nat.le_ceil _)
  have hu₈ := measured_stopped W φ m B c₀ θ (sensor_jets W φ m B) hχ htilt hr' hWidth
  have hη : 0 < Tangent.Even.offsetGain χ/8 := div_pos (Tangent.Even.offset_pos hχ) (by norm_num)
  let o := r+2*n*⌈2/θ⌉₊+2
  obtain ⟨L,hL⟩ := eventually_atTop.1 (hv f)
  obtain ⟨L',hL'⟩ := eventually_atTop.1 (hb₀ hη)
  filter_upwards [h₄ hχ r D f n (by omega) θ M hD hr',h₈ hχ r D hD' θ M,h₉,eventually_ge_atTop L,
    sampling_budget β hθ (hθ'.trans (by norm_num))
      (show 0 < 256*(1+|M|) by positivity), FreeSum.shortage M hθ,
    FreeSum.aperture_price hθ (show 0 < 256*(1+|M|) by positivity),
    (tendsto_rpow_atTop (show 0 < θ/128 by positivity)).eventually
      (eventually_ge_atTop FreeSum.normalPrice),
    eventually_ge_atTop (64:ℝ),eventually_ge_atTop FreeSum.normal256,eventually_ge_atTop Turn.stop,
    eventually_ge_atTop Reading.report_bound.choose,Shot.calibration_safe W φ m J R hβ h.half,
    row_budget W φ m B,retention W φ m B hh,stopped_prior W φ m B h.localized (sensor_jets W φ m B) θ,
    hcol,hu₈,hjump hχ r D f n q₀ q₁ (by omega) θ M hD hr',prior_adaptive W φ m hh hβ h.half J R M θ,
    hi₀ M θ n ⌈2/θ⌉₊ htilt f,eventually_ge_atTop L',active_rotated W φ m B K h.localized hh r n ⌈2/θ⌉₊ θ M c₀ hχ,
    rotated_measured W φ m hB family.profiles r n ⌈2/θ⌉₊ θ M c₀ hχ,
    hfront hχ r D f n o (by omega) θ M hη hD hr',hgreen₂,hrelay,eventually_ge_atTop L₁,charged_moment W φ m B hh] with N h₅ hslices hcal hl hbudget hshort hpallet hnoise hN hσ hτ hread₁ hsafe hfund hret hstop hscale hmeasured hslot hprior hwindow hl' hactive hrotate hnext hgreen₀ hrelay₀ hl₁ hhigh
  intro hcov A s w d u₀ ha hb he hw hy hfilter C a b c F g hg' hq ha' hb' ht'
  have hsc : d.SafeCost := fun _ hi => hsafe hcov ha hb he d.room d.fit.high
    (d.radius_upper hi) (s.scheduled d.fit hβ hi) d.room.self_of_nhds
  refine hslot hcov d ha hb he hw hy d.sensor_signals hsc g hg' hq ha' hb' c F ?_
  intro x X j hj H
  obtain ⟨hm,hp⟩ := ht' x j hj
  let z := g.geometry d.fit hg' hq
  have hz : 0 ≤ z.size :=
    mul_nonneg hg'.le (Real.rpow_nonneg (zero_le_one.trans g.ready.large) _)
  have hh : 0 ≤ H := d.request_pos (z.budget g.ready) hz x X hj.le
  have hw₀ : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hw.1
  have hw₁ : ‖w.2.1.2.1‖ ≤ 1 := (matched_bounds g hg' hq ha' hb' d.fit.low).2.2
  have hX : ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H :=
    d.trial_request g hg' hq ha' hb' x hj.le
  have hD₀ : d.physicalReadings.D j X ≤ H := by
    simpa only [pow_zero,one_mul] using d.nearby_charge g hg' hq x X hj.le
      (k:=j) (r:=0) (by omega) le_rfl
  have hden : ∀ hj' : j < Tangent.Radii.count N A θ, w.2.1.2.1/4 ≤ |d.rowDen hj'| :=
    fun hj' => d.rowDen_estimate hj' (hcal hcov d ha hb he hw hy hq hj'.le)
  obtain ⟨hs',_⟩ := hL A (hl.trans d.fit.low) d d.sensor_signals hw hy (k:=j+1) hj
  have hcert : d.Certified := fun i hi => hcal hcov d ha hb he hw hy hq hi
  have hprice : d.PulsePrices (frozenExponent q m.H K) (offsetGain χ/8) :=
    hL' A (hl'.trans d.fit.low) d hw hy
  let E (i : ℕ) := d.room.self_of_nhds.frozenCloud (level s N θ (i+1)) n (f+2+2*(4*n))
  let p := z.budget g.ready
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
  have hprev : d.PriorRates X j H := by
    intro i hi heq
    have hr : d.request p z.size x X i ≤ N^(1/100:ℝ)*H := by
      simpa only [heq] using d.request_previous g hg' hq x X hi
    obtain ⟨hl₁,hl₂⟩ := d.transfer_ratio hbudget hi
    have hread := (hgreen₀ d hw hy g (d.request_pos p hz x X hi.le) hi hl₁ hl₂
      (hscale d hsc hw₀ g hg' hq ha' hb' x hi.le) (ht' x i hi).2.drift).1
    exact ⟨hread.raise (zero_le_one.trans g.ready.large) hr,fun y =>
      (hjumps i hi y).trans (ENNReal.ofReal_le_ofReal (jump_adjacent g.ready.large hh hr))⟩
  have hprev' : d.RelayPrevious X j H := by
    intro i heq
    have hi : i < Tangent.Radii.count N A θ := by rw [← heq] at hj; exact (Nat.lt_succ_self _).trans hj
    obtain ⟨hg₀,hj₀⟩ := hprev i hi heq
    refine ⟨hg₀,?_,fun _ y => hj₀ y⟩
    have hr : d.request p z.size x X i ≤ N^(1/100:ℝ)*H := by
      simpa only [heq] using d.request_previous g hg' hq x X hi
    have hp₀ : 0 < N := zero_lt_one.trans_le g.ready.large
    have hv₀ := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ N^(-1/100:ℝ))
    rw [←mul_assoc,←Real.rpow_add hp₀,show (-1/100:ℝ)+1/100=0 by norm_num,
      Real.rpow_zero,one_mul] at hv₀
    exact fun hi' y ν hv hv' =>
      ((ht' x i hi).2.rare hi' y ν hv hv').mono (mul_le_mul_of_nonneg_left hv₀ (by positivity))
  obtain ⟨hp₀,ha₀⟩ := hL₁ A (hl₁.trans d.fit.low)
  have hact := ha₀ d hw hy hj.le
  rw [show -(1/50)*A = -A/50 by ring] at hact
  have hnear : d.NearReports hj X H := by
    intro hne _ t i y h₁ h₂
    exact (hrelay₀ d (sensor_jets W φ m B) d.sensor_signals hw hj hsc hcert
      g hg' hq ha' hb' x (hscale d hsc hw₀ g hg' hq ha' hb' x hj.le) hne
      (hp₀ d hw hy _) hact hprev' t i y ⟨h₁,h₂⟩).1
  have hpair := d.save_pairs hj X hθ' hshort hM hh hnear
  have hrare := d.filtered_rate hfilter d.sensor_signals (g.ready.large.trans d.fit.low)
    (hL A (hl.trans d.fit.low) d d.sensor_signals hw hy (k:=Tangent.Radii.count N A θ) le_rfl).2
  have hga : 1 ≤ w.2.1.2.1*A := by rw [mul_comm]; exact d.origin_lower hw
  have hp' := hp.localArcs g family.moving (hret d hw₀ hw₁) hsc hN hh hX hshort hnoise hg' hga
    (by linarith only [hθ']) hD₀ (hfund d hw).1 hread₁
    (Real.le_log_iff_exp_le (zero_lt_one.trans_le g.ready.large) |>.mpr (hfund d hw).2.2)
    hM ((Real.le_norm_self _).trans hw₁) hθ' hbudget hθ hpallet hden hσ hτ
    (hhigh d hw₀ hw₁ X hX) hrare (fun _ => hnear)
  have ha₀ := (hp'.gaussian g family.moving (hret d hw₀ hw₁) hsc hN hh hX hshort hnoise hg' hpallet
    hθ hθ' hD₀ hden (fun hj' => hcal hcov d ha hb he hw hy hq hj'.le)
    (hfund d hw) hbudget hpair (hhigh d hw₀ hw₁ X hX) hrare).point
    hbudget hh g (fun hj' hl' hhi hobs =>
      (hgreen₀ d hw hy g hh hj' hl' hhi (hscale d hsc hw₀ g hg' hq ha' hb' x hj.le) hobs).2)
  have hrel := ht j hj hj
  refine ⟨hm,⟨ha₀.free,ha₀.green,?_⟩,d.room.self_of_nhds.frozenCloud (level s N θ (j+1)) n (f+2+2*(4*n)),u,(by linarith only [hu] : 24 ≤ u),hs',hrel⟩
  intro hj' y
  exact (hjumps j hj' y).trans (ENNReal.ofReal_le_ofReal (jumpLimit_le g.ready.large hh))

end Board
end Gauge
end Critical.Shield.Method.Vary
