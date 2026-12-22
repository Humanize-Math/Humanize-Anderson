import PaperAlignment.CoordExtract
import PaperAlignment.TargetFlight
import PaperAlignment.TargetSite

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance targetBoundsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem target_bounds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hξ : 0 < ξ) (hδ : 0 < δ) (hε : 2*ξ+δ ≤ ε) :
    ∀ᶠ N : ℝ in atTop, ∀ {L J R T A K E Q C D₀ K₀ K₁ C₁ M θ S P₀ : ℝ} {v : Gauge W φ m B L}
      {p z b : State},
    SecantRates β B L N δ A K₀ →
    ∀ o : SafeOrbitRange v (-N/100) N J R δ ξ (1601*Q),
    v.SecantWindow N J R T E K₁ C₁ Q hb →
    v.RawWindowAt J R Q θ M S P₀ 1 hb →
    PowerWindow W φ m B J R N (ε/2) →
    v.Observation (-N/100) →
    p ∈ v.ReadingDomain N J R ε b → z ∈ v.ReadingDomain N J R ε b →
    ‖kinetic b‖ ≤ β/1024 →
    Meter.SegmentFlightMargin β D₀ o.H N δ ξ ε → Meter.Control D₀ C →
    Meter.capacity o.H ≤ K/2 → C*(1+Meter.capacity o.H) ≤ K/2 → 0 < K →
    4800*R ≤ Real.sqrt N →
    (∀ {x : State} {u : ℝ}, Trajectory.Body.Safe β J L x →
       MeanPath.Interior (v.sample x) P R u → v.FreeLevel x) →
    ∀ ρ₀ : ℝ, |ρ₀| < R → ∀ c : ℝ → ℝ, v.TargetTrack J R T ρ₀ p z c →
    ∀ k : ℕ, 0 < arcSize N p z k → ∀ i < k, ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
    ∀ n : ℕ, L ∈ Icc (n:ℝ) (n+1) →
    ∀ F ≥ lineCost C D₀ (K/2), 0 ≤ F →
      v.CoordStability N b p z c k i n r (6*(F*N^(-δ))) := by
  filter_upwards [target_flight_terminal W φ m B hξ hδ hε,eventually_ge_atTop (2:ℝ)] with N hend hn
  intro L J R T A K E Q C D₀ K₀ K₁ C₁ M θ S P₀ v p z b rates o s g hpow ho hp hz hm
    hmar hct hK hK' hk hR hfree ρ₀ hρ c h k hw i hi
  have w := s.strip
  have hN := zero_lt_one.trans_le s.scale
  have hboard := s.target_site g hp.1 hz.1 h hi hρ hR hfree hw
  have he' : 0 < ε := by linarith only [hδ,hξ,hε]
  have hder := h.line_derivative w hi hpow hb he' hn s.low s.high s.opening.small ho hm hp hz
  have ht := hend rates o h w hp hz ho hi hw hm hmar hct hK hK' hk
  filter_upwards [hboard,hder,ht] with r h₁ h₂ h₃ hr n hl F hF hf
  exact coord_extract hn s.low s.high hl (by positivity) (h₂ hr)
    ((h₃ hr (h₁ hr)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hF (by positivity)) hw.le))

end Gauge
end Critical.Shield.Method.Vary
