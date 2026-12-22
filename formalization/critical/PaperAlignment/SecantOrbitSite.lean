import PaperAlignment.SecantMassVelocity

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantOrbitSiteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- Smallness at the two original endpoints suffices on every segment. -/
theorem arc_matrix_bound {D : ℝ} (hx : ‖kinetic p‖ ≤ D) (hz : ‖kinetic z‖ ≤ D)
    (hi : i < k) (hr : r ∈ Icc (0:ℝ) 1) :
    ‖arcMatrix p z k i r‖ ≤ D := by
  let t := segmentAt k i r
  have ht := segment_mem hi hr
  have h₀ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have he : arcMatrix p z k i r = (1-t) • kinetic p + t • kinetic z := by
    change kinetic p + t • (kinetic z - kinetic p) = _
    rw [smul_sub,sub_smul,one_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg h₀,Real.norm_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx h₀)
    (mul_le_mul_of_nonneg_left hz ht.1)).trans_eq (by ring)

variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Q : ℝ}

def secantJet (p z : State) (c : ℝ → ℝ) (k i : ℕ) (r N : ℝ) :=
  arcDirection (secantPath p z c k i) r (secantSlope p z k i r)
    ((arcSize N p z k/N) • secantDirection N p z k)

theorem SecantOpening.orbit (o : v.SecantOpening T N J)
    (h : v.ZeroMassTrack J R T p z c) (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hn : 1 ≤ N)
    (hl : N ≤ L) (hu : L ≤ 2*N) (hw : 0 < arcSize N p z k)
    (hb : β ≤ 1/100000000)
    (h₁ : ‖kinetic p‖ ≤ Tangent.Origin.root N/N)
    (h₂ : ‖kinetic z‖ ≤ Tangent.Origin.root N/N)
    (hf : v.Line (secantPath p z c k i) r (secantSlope p z k i r))
    (fr : v.FreeLevel (secantPath p z c k i r))
    (hQ : 1 ≤ Q) (hJ : 4*(2*C+1)*1601*Q < J)
    (hd : v.SecantWalk (secantPath p z c k i r) (secantJet p z c k i r N) C
      (Q*(arcSize N p z k/N))) :
    v.OrbitSite (secantPath p z c k i) r (secantSlope p z k i r) (-N/100) N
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
  exact ⟨hl,hu,by linarith only [hl],hy,(h.2 _ hr₀).2.2,(h.2 _ hr₀).2.1,fr,hf,hs,ha,hm,hg,
    (e.matrix_close hr₀).trans o.rates.range,arc_matrix_bound h₁ h₂ hi hr',ht,
    secant_size_le e o.rates.small w.region.small hp hu hi⟩


end Gauge
end Critical.Shield.Method.Vary
