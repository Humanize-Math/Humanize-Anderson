import PaperAlignment.SecantBoardStart
import PaperAlignment.SecantPrefixCost
import PaperAlignment.CommonSegmentCosts

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantPhysicalTestsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- Local estimates on the actual physical path. The endpoint comparison,
the differentiated mass bound and the closing insertion are not inputs. -/
def PhysicalStripTests (v : Gauge W φ m B L) (J R T : ℝ) (p z : State)
    (N Q K δ C V θ S₀ : ℝ) : Prop :=
  ∀ c : ℝ → ℝ, v.ZeroMassTrack J R T p z c →
    let k := GridLine.count N
    ∀ i < k,
      let a := chordAnchor p z k i
      let U := secantDirection N p z k
      let Z := arcSize N p z k
      (∀ t ∈ Icc (0:ℝ) 1, ‖arcMatrix p z k i t-a‖ ≤ (L^4)⁻¹) →
      ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
        let S := v.stripTable (-N/100) p z c k i r
        let f := secantPath p z c k i
        let e := secantJet p z c k i r N
        (∀ j ≤ S.n, ∀ᵐ x ∂μ₀, HasDerivAt
          (fun u => Meter.reaction ((v.stripTable (-N/100) p z c k i u).d j) (S.t j) a x)
          (S.P j x) r) →
        0 < Z → v.Line f r (secantSlope p z k i r) → HasDerivAt f e r →
        v.SecantBoardTest f r e Q (Z/N) C V θ S₀ ∧
        (v.NaturalResponse (f r) e (2*(2*C+1)*1601*Q*secantNorm L p z k) →
         v.OrbitSite f r (secantSlope p z k i r) (-N/100) N (Z/N) J R (1601*Q) U →
         Nonempty (SecantPrefixProfiles μ₀ S a U Z K N δ))

theorem SecantWindow.orbit_profiles (v₀ : v.SecantWindow N J R T A K₀ C Q hb)
    (w : SecantGridWindow β C V θ S L) (hc : Tangent.Reading.charge ≤ C)
    (ho : v.Observation (-N/100))
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (h₁ : ‖kinetic p‖ ≤ Tangent.Origin.root N/N)
    (h₂ : ‖kinetic z‖ ≤ Tangent.Origin.root N/N)
    (ht : v.PhysicalStripTests J R T p z N Q K δ C V θ S) :
    v.OrbitProfiles J R T p z N (1601*Q) K δ := by
  intro c h k i hi a U Z hm
  filter_upwards [h.secant_line v₀.strip hx hz hi,ht c h i hi hm,
    v₀.joint h hx hz hi hm,
    h.last_transport v₀.strip hx hz v₀.opening.small hi ho]
    with r hf hg hj hs hr d hP hw
  have he : HasDerivAt (secantPath p z c k i) (secantJet p z c k i r N) r :=
    (hf hr).arc_direction (arcMatrix_derivative (zero_lt_one.trans_le v₀.scale) hw i r)
  obtain ⟨hb₀,hb₁⟩ := hg hr hP hw (hf hr) he
  have hpx := v₀.panels w hc h hx hz hi hr hw hb₀
  have joint₀ := hj hr hw hpx
  have site := joint₀.2.1 h₁ h₂
  obtain ⟨g⟩ := hb₁ joint₀.2.2.2.1 site
  exact ⟨site,g.complete (j:=v.grid.firstFace (-N/100)) rfl (hs hr).1 (hs hr).2⟩

end Gauge
end Critical.Shield.Method.Vary
