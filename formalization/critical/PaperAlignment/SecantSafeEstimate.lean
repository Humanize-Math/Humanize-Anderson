import PaperAlignment.SecantSafeBoard
import PaperAlignment.SecantFlightEnd
import PaperAlignment.SecantVelocityIntegral
import PaperAlignment.SecantMeasured

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantSafeEstimateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem board_estimate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hξ : 0 < ξ) (hδ : 0 < δ) (hε : 2*ξ+δ ≤ ε) :
    ∀ᶠ N : ℝ in atTop, ∀ {L J R T A K E Q C D₀ K₀ K₁ C₁ V θ S : ℝ} {v : Gauge W φ m B L}
      {p z b : State},
    SecantRates β B L N δ A K₀ →
    ∀ o : SafeOrbitRange v (-N/100) N J R δ ξ (1601*Q),
    v.SecantWindow N J R T E K₁ C₁ Q hb →
    SecantGridWindow β C₁ V θ S L → Tangent.Reading.charge ≤ C₁ →
    PowerWindow W φ m B J R N (ε/2) →
    v.SecantAt J R T N ε → v.Observation (-N/100) →
    p ∈ v.ReadingDomain N J R ε b → z ∈ v.ReadingDomain N J R ε b →
    ‖kinetic b‖ ≤ β/1024 →
    Meter.SegmentFlightMargin β D₀ o.H N δ ξ ε → Meter.Control D₀ C →
    Meter.capacity o.H ≤ K/2 → C*(1+Meter.capacity o.H) ≤ K/2 → 0 < K →
    v.SecantBoardRows J R T p z N Q C₁ V θ S →
    v.secantError N p z b ≤
      2*(lineCost C D₀ (K/2)*N^(-δ))*(‖kinetic z-kinetic p‖ + N⁻¹*|clock z-clock p|) +
        Real.exp (-(1/400)*N) := by
  filter_upwards [flight_terminal W φ m B hξ hδ hε,
    hold_budget (by norm_num : (0:ℝ) < 1/400),eventually_ge_atTop (2:ℝ)]
    with N hend hh hn
  intro L J R T A K E Q C D₀ K₀ K₁ C₁ V θ S v p z b rates o s g hcharge hpow hs ho hp hz hm
    hmar hct hK hK' hk hrows
  have w := s.strip
  have hN := zero_lt_one.trans_le s.scale
  have hw' : 0 ≤ Secant.weight N (clock z-clock p) (kinetic z-kinetic p) := by
    unfold Secant.weight
    positivity
  rcases hw'.eq_or_lt with h₄|h₄
  · have hh' := coupling_error hn w.region.small hp hz hs.1 h₄.symm
    have hg : ‖kinetic z-kinetic p‖ + N⁻¹*|clock z-clock p| = 0 := by
      unfold Secant.weight at h₄
      have hh := congrArg (fun x : ℝ => N⁻¹*x) h₄.symm
      simpa only [mul_add,inv_mul_cancel_left₀ hN.ne',mul_zero,add_comm] using hh
    rwa [hg,mul_zero,zero_add]
  obtain ⟨c,h⟩ := w.zero_mass hp.1 hz.1
  apply h.integral_secant w hn hp hz (hs.2.1 b) hs.1 hh
  intro i hi
  have he := Chord.safe_ends hp.1 hz.1 v.pos
  have hw := arcSize_pos (GridLine.size hn (le_refl (1:ℝ))).1 h₄
  have hboard := s.safe_board g hcharge hp.1 hz.1 hrows h hi
    (fun _ ht => chord_local he hN s.high w.narrow i ht)
  have he' : 0 < ε := by linarith only [hδ,hξ,hε]
  have hder := h.line_derivative w hi hpow hb he' hn s.low s.high s.opening.small ho hm hp hz
  have ht := hend rates o h w hp hz ho hi hw hm hmar hct hK hK' hk
  filter_upwards [hboard,hder,ht] with r h₁ h₂ h₃ hr
  rw [(h₂ hr).deriv]
  exact h₃ hr (h₁ hr hw).1

end Gauge
end Critical.Shield.Method.Vary
