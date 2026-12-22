import PaperAlignment.SecantSafeEstimate
import PaperAlignment.SecantPhysicalFamily

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantSafeFamilyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def BoardSecants (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B δ ξ : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ T in atTop, ∀ᶠ C in atTop, ∀ᶠ Q in atTop, ∀ᶠ J in atTop,
    ∀ ε > (0:ℝ), 2*ξ+δ ≤ ε → ∃ D > (0:ℝ),
    ∀ θ > (0:ℝ), θ ≤ 1/5000 → ∀ S > (0:ℝ), ∀ V : ℝ,
    ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L), N ≤ L → L ≤ 2*N →
      ∀ b p z : State, p ∈ v.ReadingDomain N J R ε b → z ∈ v.ReadingDomain N J R ε b →
        v.SecantBoardRows J R T p z N Q C V θ S →
        v.secantError N p z b ≤
          D*N^(-δ)*(‖kinetic z-kinetic p‖ + N⁻¹*|clock z-clock p|) + Real.exp (-(1/400)*N)

theorem board_secants (hB : 0 < B) (family : Family m)
    (hf : SecantFamilies W φ m B hb) (hs : MeasuredSecants W φ m B)
    (hclock : Trajectory.Chart.ClockFamily W φ m B)
    (hξ : 0 < ξ) (hδ : 0 < δ) (hd : δ < 1/200)
    (ho : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ Q ≥ (0:ℝ), ∃ H : ℝ, ∀ᶠ N in atTop,
      ∀ {L : ℝ}, N ≤ L → L ≤ 2*N → ∀ v : Gauge W φ m B L,
        ∃ o : SafeOrbitRange v (-N/100) N J R δ ξ Q, o.H = H) :
    BoardSecants W φ m B δ ξ := by
  obtain ⟨A₀,hA₀⟩ := Meter.Trace.nearby
  obtain ⟨M,hM⟩ : ∃ M, Ample M := by
    obtain ⟨M,h₁,h₂,h₃⟩ := ((eventually_ge_atTop (6:ℝ)).and
      ((eventually_ge_atTop (20*continuum)).and (eventually_ge_atTop (1/(4*continuum))))).exists
    exact ⟨M,h₁,h₂,h₃⟩
  have hscale := secant_rates q.beta hB hδ (by linarith only [hd]) hM hA₀
  filter_upwards [hf,ho,hs,hclock] with R hR hor hsR hcl
  filter_upwards [hR,hsR] with T ⟨K₀,hK₀,hw⟩ hst
  filter_upwards [eventually_ge_atTop K₀,eventually_ge_atTop Tangent.Reading.charge] with C hc hC
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (400*C*(1024/β^2)/1601)]
    with Q hQ hq
  have hp := hw C hc Q hQ (by linarith only [hq])
  filter_upwards [hp,hor,hst,hcl] with J ⟨A,hA⟩ hJ h₁ ⟨_,rates,e,h,hg⟩ ε he hε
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
  let D := max 1 (2 * lineCost C' D₀ (K/2))
  refine ⟨D,zero_lt_one.trans_le (le_max_left _ _),fun θ hθ ht S hS V => ?_⟩
  filter_upwards [hA,hH,hmar,hscale,hpow,h₁ ε he,chord_measure_size q.beta he,
    board_estimate (hb:=hb) W φ m B hξ hδ hε,
    secant_grid_windows q.beta hb (hK₀.trans hc) V hθ ht hS,eventually_gt_atTop (0:ℝ)]
    with N ha ho hm hr hw hs hsize hest hgrid hN L v hl hu b p z hx hz hrows
  obtain ⟨o,heq⟩ := ho hl hu v
  obtain ⟨hl',hu'⟩ := v.site_shot hB hb hl hu
  obtain ⟨_,hsmall⟩ := hsize hl
  have hmar' : Meter.SegmentFlightMargin β D₀ o.H N δ ξ ε := by
    have hh := o.rotation.second.1
    rw [heq] at hh ⊢
    exact hm hh
  have htest := hest (K:=K) (hr.2 L hl) o (ha v hl hu) (hgrid L hl) hC hw (hs v hl hu).1
    ⟨hl',hu'⟩ hx hz (hsmall p b hx.1.small hx.2.2) hmar' hC' (by rw [heq]; linarith only [hk₁])
    (by rw [heq]; linarith only [hk₂]) hk hrows
  refine htest.trans (add_le_add ?_ le_rfl)
  rw [←mul_assoc 2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (by positivity)) (by positivity)

end Gauge
end Critical.Shield.Method.Vary
