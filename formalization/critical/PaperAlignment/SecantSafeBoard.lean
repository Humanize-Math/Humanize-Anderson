import PaperAlignment.SecantSafeStart
import PaperAlignment.SecantBoardStart

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantSafeBoardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def SecantBoardRows (v : Gauge W φ m B L) (J R T : ℝ) (p z : State)
    (N Q C V θ S₀ : ℝ) : Prop :=
  ∀ c : ℝ → ℝ, v.ZeroMassTrack J R T p z c →
    let k := GridLine.count N
    ∀ i < k,
      let a := chordAnchor p z k i
      let Z := arcSize N p z k
      (∀ t ∈ Icc (0:ℝ) 1, ‖arcMatrix p z k i t-a‖ ≤ (L^4)⁻¹) →
      ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
        let f := secantPath p z c k i
        let e := secantJet p z c k i r N
        0 < Z → v.Line f r (secantSlope p z k i r) → HasDerivAt f e r →
        v.SecantBoardTest f r e Q (Z/N) C V θ S₀

theorem SecantWindow.safe_board (v₀ : v.SecantWindow N J R T A K₀ C Q hb)
    (w : SecantGridWindow β C V θ S L) (hc : Tangent.Reading.charge ≤ C)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (ht : v.SecantBoardRows J R T p z N Q C V θ S)
    (h : v.ZeroMassTrack J R T p z c)
    (hi : i < GridLine.count N)
    (hm : ∀ t ∈ Icc (0:ℝ) 1,
      ‖arcMatrix p z (GridLine.count N) i t-chordAnchor p z (GridLine.count N) i‖ ≤ (L^4)⁻¹) :
    ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
      let k := GridLine.count N
      let f := secantPath p z c k i
      let e := secantJet p z c k i r N
      let Z := arcSize N p z k
      0 < Z →
      v.SafeOrbitSite f r (secantSlope p z k i r) (-N/100) N (Z/N) J R (1601*Q)
        (secantDirection N p z k) ∧
      v.NaturalResponse (f r) e (2*(2*C+1)*1601*Q*secantNorm L p z k) := by
  filter_upwards [h.secant_line v₀.strip hx hz hi,ht c h i hi hm,v₀.joint h hx hz hi hm]
    with r hf hg hj hr k f e Z hw
  have he : HasDerivAt f e r :=
    (hf hr).arc_direction (arcMatrix_derivative (zero_lt_one.trans_le v₀.scale) hw i r)
  have hpx := v₀.panels w hc h hx hz hi hr hw (hg hr hw (hf hr) he)
  have hj₁ := hj hr hw hpx
  obtain ⟨_,hs,hin⟩ := h.2 _ (segment_mem hi (Ioo_subset_Icc_self hr))
  exact ⟨v₀.opening.safe_orbit h v₀.strip hx hz hi hr v₀.scale v₀.low v₀.high hw hb
    (hf hr) (v₀.free hs hin) v₀.bound v₀.slack hj₁.1,hj₁.2.2.2.1⟩

end Gauge
end Critical.Shield.Method.Vary
