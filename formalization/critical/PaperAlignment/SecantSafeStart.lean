import PaperAlignment.SecantPanelControl
import PaperAlignment.CommonSafeSite
import PaperAlignment.SecantBounded

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantSafeStartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem SecantOpening.safe_orbit (o : v.SecantOpening T N J)
    (h : v.ZeroMassTrack J R T p z c) (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hn : 1 ≤ N)
    (hl : N ≤ L) (hu : L ≤ 2*N) (hw : 0 < arcSize N p z k)
    (hb : β ≤ 1/100000000)
    (hf : v.Line (secantPath p z c k i) r (secantSlope p z k i r))
    (fr : v.FreeLevel (secantPath p z c k i r))
    (hQ : 1 ≤ Q) (hJ : 4*(2*C+1)*1601*Q < J)
    (hd : v.SecantWalk (secantPath p z c k i r) (secantJet p z c k i r N) C
      (Q*(arcSize N p z k/N))) :
    v.SafeOrbitSite (secantPath p z c k i) r (secantSlope p z k i r) (-N/100) N
      (arcSize N p z k/N) J R (1601*Q) (secantDirection N p z k) := by
  have hp := zero_lt_one.trans_le hn
  have hs := div_pos hw hp
  have e := Chord.safe_ends hx hz v.pos
  have hg := secant_slope e w.region.range w.region.small o.rates.small hi hr hp hl hw
  have ha := secantDirection_bound hp p z k
  obtain ⟨hm,ht⟩ := SecantWalk.velocity (f := secantPath p z c k i) (r := r)
    hd hn hl hs hQ hg ha hJ
  have hr' := Ioo_subset_Icc_self hr
  have hr₀ := segment_mem hi hr'
  have hy : -N/100 ≤ -(2*β)*L := by
    linarith only [mul_le_mul_of_nonneg_right hb v.pos.le,hu,hp]
  have hin := (h.2 _ hr₀).2.2
  exact ⟨hl,hu,by linarith only [hl],hy,⟨hin.trusted,rfl,hin.bound⟩,(h.2 _ hr₀).2.1,fr,hf,hs,ha,hm,hg,
    (e.matrix_close hr₀).trans o.rates.range,safe_kinetic_size hp hl (h.2 _ hr₀).2.1,ht,
    secant_size_le e o.rates.small w.region.small hp hu hi⟩


end Gauge
end Critical.Shield.Method.Vary
