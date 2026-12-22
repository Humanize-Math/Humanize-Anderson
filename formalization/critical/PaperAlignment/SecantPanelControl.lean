import PaperAlignment.SecantFamily
import PaperAlignment.SecantBounded

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantPanelControlFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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

variable {hb : β ≤ 1/100000000}

theorem SecantWindow.joint (v₀ : v.SecantWindow N J R T A K C Q hb)
    (h : v.ZeroMassTrack J R T p z c)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hi : i < k)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, ‖arcMatrix p z k i t - chordAnchor p z k i‖ ≤ (L^4)⁻¹) :
    ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 → 0 < arcSize N p z k →
      let f := secantPath p z c k i
      let e := secantJet p z c k i r N
      let σ := arcSize N p z k / N
      v.SecantPanels f r e K C (Q*σ) →
      v.SecantWalk (f r) e C (Q*σ) ∧
      (‖kinetic p‖ ≤ Tangent.Origin.root N/N → ‖kinetic z‖ ≤ Tangent.Origin.root N/N →
        v.OrbitSite f r (secantSlope p z k i r) (-N/100) N σ J R (1601*Q)
          (secantDirection N p z k)) ∧
      HasDerivAt f e r ∧
      v.NaturalResponse (f r) e (2*(2*C+1)*1601*Q*secantNorm L p z k) ∧
      cellMassSpeed L N J σ f r ∧
      v.TerminalControl (f r) e (1601*Q*σ) ∧
      ∀ {d H η : ℝ}, 65 ≤ d → 1280001 ≤ H → η ≤ 1 → arcFee N ≤ η →
        let a := chordAnchor p z k i
        let F := Meter.chordBare N p z k i
        let U := secantDirection N p z k
        let Z := arcSize N p z k
        let g := v.stripTable (-N/100) p z c k i r
        Meter.Close (F r) (deriv F r) a U ((g.data μ₀ a U Z N).b 0)
          ((g.data μ₀ a U Z N).v 0) Z N d η H := by
  have o := v₀.opening
  have w := v₀.strip
  have hc := zero_le_one.trans (v₀.size.trans v₀.price)
  filter_upwards [h.secant_line w hx hz hi,o.control (y:=-N/100) h w hx hz hi v₀.scale
    v₀.low v₀.high hm v₀.bound hc v₀.slack] with r hf hg hr hw f e σ hd
  obtain ⟨_,hs,hin⟩ := h.2 _ (segment_mem hi (Ioo_subset_Icc_self hr))
  have fr : v.FreeLevel (f r) := v₀.free hs hin
  have he := o.bounded_panels h w hx hz hi hr v₀.scale v₀.low hw (hf hr) fr
    v₀.walk v₀.size v₀.bound v₀.cap hd
  refine ⟨he,fun h₁ h₂ => ?_,hg hr hw he⟩
  exact o.orbit h w hx hz hi hr v₀.scale v₀.low v₀.high hw hb h₁ h₂ (hf hr) fr v₀.bound
    v₀.slack he

end Gauge
end Critical.Shield.Method.Vary
