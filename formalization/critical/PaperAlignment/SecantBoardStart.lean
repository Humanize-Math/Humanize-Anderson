import PaperAlignment.SecantGridWindow
import PaperAlignment.SecantPanelControl
import PaperAlignment.SecantRecorded

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantBoardStartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {hb : β ≤ 1/100000000}

def SecantBoardTest (v : Gauge W φ m B L) (f : ℝ → State) (r : ℝ) (e : State)
    (Q σ C V θ S : ℝ) : Prop :=
  ∀ (hf : v.FreeLevel (f r)) (h : v.Room (-L,f r,0))
    (p : FlatGrid L β θ) (ρ : Regime C L θ)
    (hr : Prepared p.cells (annulus L θ) L (Tangent.Radii.window L S))
    (hg : 0 < (f r).2.1) (hq : (f r).2.1^2 * L ≤ 64),
    ∃ (E : Set (ℕ → Ω)) (he : MeasurableSet E),
      let b := FlatBoard.create h p hr hf.around he
      b.SecantData ρ hg hq e Q σ → b.SecantRows ρ hg hq e (Q*σ) V

theorem SecantWindow.panels (v₀ : v.SecantWindow N J R T A K C Q hb)
    (w : SecantGridWindow β C V θ S L) (hc : Tangent.Reading.charge ≤ C)
    (h : v.ZeroMassTrack J R T p z c)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hw : 0 < arcSize N p z k)
    (ht : v.SecantBoardTest (line₀) r (secantJet p z c k i r N) Q (arcSize N p z k/N) C V θ S) :
    v.SecantPanels (line₀) r (secantJet p z c k i r N) K C (Q*(arcSize N p z k/N)) := by
  obtain ⟨_,hs,hin⟩ := h.2 _ (segment_mem hi (Ioo_subset_Icc_self hr))
  have fr : v.FreeLevel ((line₀) r) := v₀.free hs hin
  have hp := zero_lt_one.trans_le v₀.scale
  have hu := div_pos hw hp
  have h₀ : v.Room (-L,(line₀) r,0) := fr.around.self_of_nhds
  obtain ⟨hg,hq⟩ := Plate.coupling (plate_at_base hs) v.pos le_rfl
  obtain ⟨g⟩ := w.mesh
  obtain ⟨E,he,hB⟩ := ht fr h₀ g w.regime (w.ready g) hg hq
  let d := FlatBoard.create h₀ g (w.ready g) fr.around he
  have hm := secant_slope (Chord.safe_ends hx hz v.pos) v₀.strip.region.range
    v₀.strip.region.small v₀.opening.rates.small hi hr hp v₀.low hw
  have hprice := secant_covariance_speed_price q.beta (by linarith only [hb])
    (v₀.size.trans v₀.price) v₀.cap
  have hd := d.secant_data w.regime hg hq v₀.scale v₀.low v₀.high hs hu hm
    (secantDirection_bound hp p z k) v₀.bound hprice
  exact (hB hd).panels hd.1 v₀.size v₀.price (mul_nonneg (zero_le_one.trans v₀.bound) hu.le)
    w.price hc (w.small hg hq)

end Gauge
end Critical.Shield.Method.Vary
