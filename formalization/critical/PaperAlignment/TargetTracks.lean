import PaperAlignment.TargetBounds
import PaperAlignment.TargetUnique
import PaperAlignment.SecantFree
import PaperAlignment.SecantSafeFamily
import PaperAlignment.CommonSafePaper

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance targetTracksFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
open Trajectory (RightSlope)
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {Q X σ : ℝ} {e : State}
local notation "line₀" => secantPath p z c k i
local notation "pt₀" => secantInput L (line₀) r

open Tangent.Radii Tangent.Cylindrical.Local.Lattice

variable {θ S U V : ℝ} {f : ℝ → State} {h : v.Room (-L,f r,0)}

variable {hb : β ≤ 1/100000000} {K₀ : ℝ}
open Meter.Trace.Growth

def TargetTracks (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B δ ξ : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ T : ℝ in atTop, ∀ᶠ J in atTop,
    ∀ ε > (0:ℝ), 2*ξ+δ ≤ ε → ∃ D > (0:ℝ),
    ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L), N ≤ L → L ≤ 2*N →
      ∀ b p z : State, p ∈ v.ReadingDomain N J R ε b → z ∈ v.ReadingDomain N J R ε b →
        ∀ u : ℝ, |u| < R →
        (∃ c, v.TargetTrack J R T u p z c ∧
          ∀ t ∈ Icc (0:ℝ) 1,
            let f := fun y => Chord.atMass p z (t,y)
            v.lastHeight (f (c t)) = (f (c t)).2.1^2 * u ∧
            ∀ y : ℝ, Inside L (f y) → MeanPath.Interior (v.sample (f y)) P R u → y = c t) ∧
        ∀ c : ℝ → ℝ, v.TargetTrack J R T u p z c →
        ∀ k : ℕ, 0 < arcSize N p z k → ∀ i < k, ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
          ∀ n : ℕ, L ∈ Icc (n:ℝ) (n+1) →
          v.CoordStability N b p z c k i n r (D*N^(-δ))

theorem target_tracks (hB : 0 < B) (family : Family m)
    (hf : SecantFamilies W φ m B hb) (hs : MeasuredSecants W φ m B)
    (hclock : Trajectory.Chart.ClockFamily W φ m B)
    (hξ : 0 < ξ) (hδ : 0 < δ) (hd : δ < 1/200)
    (hfree : Trajectory.Chart.FreeFamily W φ m B)
    (htr : ∀ᶠ R in atTop, ∀ᶠ T in atTop, ∀ᶠ J in atTop, ∃ A : ℝ, 5*R ≤ A ∧
           ∀ᶠ L in atTop, ∀ v : Gauge W φ m B L, v.ChordStrip J R A T)
    (ho : SafeOrbitWindows W φ m B δ ξ)
    (hrates : ∀ᶠ R in atTop, RawJumpRates W φ m B R ∧ Board.SafeRawTrialRates W φ m B R) :
    TargetTracks W φ m B δ ξ := by
  obtain ⟨A₀,hA₀⟩ := Meter.Trace.nearby
  obtain ⟨M,hM⟩ : ∃ M, Ample M := by
    obtain ⟨M,h₁,h₂,h₃⟩ := ((eventually_ge_atTop (6:ℝ)).and
      ((eventually_ge_atTop (20*continuum)).and (eventually_ge_atTop (1/(4*continuum))))).exists
    exact ⟨M,h₁,h₂,h₃⟩
  have hscale := secant_rates q.beta hB hδ (by linarith only [hd]) hM hA₀
  filter_upwards [hf,ho,hs,hclock,hrates,htr] with R hR hor hsR hcl ⟨hju,htr⟩ htg
  filter_upwards [hR,hsR,htg] with T ⟨K₀,hK₀,hw⟩ hst htar
  let C := K₀
  let Q := max 1 (max (400*C*(1024/β^2)/1601) (768*(48*(1024/β^2))/1601))
  have hQ : 1 ≤ Q := le_max_left _ _
  have hq : 400*C*(1024/β^2)/1601 ≤ Q := (le_max_left _ _).trans (le_max_right _ _)
  have hc : 768*(48*(1024/β^2)) ≤ 1601*Q := by
    have hh : 768*(48*(1024/β^2))/1601 ≤ Q := (le_max_right _ _).trans (le_max_right _ _)
    linarith only [hh]
  have hp := hw C le_rfl Q hQ (by linarith only [hq])
  have hrw := raw_window_ranges hju htr hc hb
  filter_upwards [hp,hor,hst,hcl,hrw,htar,hfree R] with J ⟨A,hA⟩ hJ h₁ ⟨_,rates,e,h,hg⟩ ⟨θ,M,S,P₀,hw₀⟩ ⟨A',hA',hv⟩ hf' ε he hε
  obtain ⟨H,hH⟩ := hJ (1601*Q) (by linarith only [hQ])
  let D₀ := max 1 (max (2*H) Meter.shellConstant)
  have hD₁ : 2*H ≤ D₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hD₂ : Meter.shellConstant ≤ D₀ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C',hC'⟩ := Meter.control_exists (zero_lt_one.trans_le (le_max_left _ _) : 0 < D₀)
  obtain ⟨K,hk,hk₁,hk₂⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_ge_atTop (2*Meter.capacity H)).and
    (eventually_ge_atTop (2*(C'*(1+Meter.capacity H)))))).exists
  have hmar : ∀ᶠ N in atTop, 1 ≤ H → Meter.SegmentFlightMargin β D₀ H N δ ξ ε := by
    by_cases h₀ : 1 ≤ H
    · exact (Meter.segment_flight_margins β hδ hξ (by linarith only [hε,hδ,hξ] : ξ < ε)
        h₀ hD₁ hD₂).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (h₀ h).elim
  have he' := half_pos he
  have hpow := power_window hb he' (site_power_uniform h hB hb family he') hg
  let D := max 1 (lineCost C' D₀ (K/2))
  have hp : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hsqrt : Tendsto Real.sqrt atTop atTop := by
    simpa only [show Real.sqrt = fun x : ℝ => x^(1/2:ℝ) from funext Real.sqrt_eq_rpow] using
      tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp (hv.and hf')
  refine ⟨6*D,by positivity,?_⟩
  filter_upwards [hA,hH,hmar,hscale,hpow,h₁ ε he,chord_measure_size q.beta he,
    target_bounds (hb:=hb) W φ m B hξ hδ hε,
    hw₀,eventually_gt_atTop (0:ℝ),eventually_ge_atTop L₀,hsqrt.eventually (eventually_ge_atTop (4800*R))]
    with N ha ho hm hr hw hs hsize hest hgrid hN hL hR₀ L v hl hu b p z hx hz u hρ
  obtain ⟨hch,hfree'⟩ := hL₀ L (hL.trans hl)
  obtain ⟨o,heq⟩ := ho hl hu v
  obtain ⟨hl',hu'⟩ := v.site_shot hB hb hl hu
  obtain ⟨_,hsmall⟩ := hsize hl
  have hmar' : Meter.SegmentFlightMargin β D₀ o.H N δ ξ ε := by
    have hh := o.rotation.second.1
    rw [heq] at hh ⊢
    exact hm hh
  have htest := hest (K:=K) (hr.2 L hl) o (ha v hl hu) (hgrid v hl) hw
    ⟨hl',hu'⟩ hx hz (hsmall p b hx.1.small hx.2.2) hmar' hC' (by rw [heq]; linarith only [hk₁])
    (by rw [heq]; linarith only [hk₂]) hk
  refine ⟨(hch v).target_mass hA' hx.1 hz.1 hρ,?_⟩
  intro c hc k hk i hi
  filter_upwards [htest hR₀ (hfree' v) u hρ c hc k hk i hi] with r h₀ hr n hn
  rw [mul_assoc]
  exact h₀ hr n hn D (le_max_right _ _) hp.le

end Gauge
end Critical.Shield.Method.Vary
