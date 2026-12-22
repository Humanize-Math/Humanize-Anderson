import PaperAlignment.SecantRawBalance

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantRawSiteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1000000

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
variable {θ S U V M : ℝ} {f : ℝ → State} {h : v.Room (-L,f r,0)}
variable {hb : β ≤ 1/100000000}

variable {K₀ C₀ : ℝ}

structure RawWindowAt (v : Gauge W φ m B L) (J R Q θ M S K C : ℝ)
    (hb : β ≤ 1/100000000) : Prop where
  start : v.WalkWindow J K C hb
  cost : 768*(48*(1024/β^2)) ≤ 1601*Q
  slack : 4*1601*Q < J
  large : 1024 < J
  scale : 12*L ≤ Real.exp (5*L)
  small : L^(1/50:ℝ) ≤ L/4
  length : 100 ≤ Real.log L
  jump : RawJumpAt W φ m B J R θ S L
  trial : Board.SafeRawTrialAt W φ m B J R θ M S L
  grids : ∀ {w : Input} (hw : ∀ᶠ u in 𝓝 w, v.Room u),
    ∃ (d : Board v w L θ M) (p : FlatBoard d.room.self_of_nhds θ S),
      d.good = hw.self_of_nhds.safe (Board.level v L θ (Tangent.Radii.count L L θ)) ∧
      p.good = hw.self_of_nhds.safe (v.grid.firstFace (-β*L)) ∧
      d.FilteredAtEnd ∧ p.MeasuredEnd

theorem SecantWindow.raw_site (s : v.SecantWindow N J R T A K₀ C₀ Q hb)
    (w : v.RawWindowAt J R Q θ M S K C hb)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (h : v.ZeroMassTrack J R T p z c) (hi : i < k)
    (hw : 0 < arcSize N p z k) :
    ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
      v.SafeOrbitSite (line₀) r (secantSlope p z k i r) (-N/100) N (arcSize N p z k/N)
        J R (1601*Q) (secantDirection N p z k) := by
  filter_upwards [h.secant_line s.strip hx hz hi] with r hf hr
  have hp := zero_lt_one.trans_le s.scale
  have hs := div_pos hw hp
  have e := Chord.safe_ends hx hz v.pos
  have hg := secant_slope e s.strip.region.range s.strip.region.small s.opening.rates.small hi hr hp s.low hw
  have ha := secantDirection_bound hp p z k
  let f := secantPath p z c k i
  let e₀ := secantJet p z c k i r N
  have he : HasDerivAt f e₀ r := (hf hr).arc_direction (arcMatrix_derivative hp hw i r)
  have hr₀ := segment_mem hi (Ioo_subset_Icc_self hr)
  obtain ⟨_,hsafe,hin⟩ := h.2 _ hr₀
  have fr : v.FreeLevel (f r) := s.free hsafe hin
  obtain ⟨d,p₀,hd,hp₀,hfil,hend⟩ := w.grids fr.around
  have hgain := secant_velocity_price (f:=f) (r:=r) s.scale hs (le_refl 1) hg ha
  rw [one_mul] at hgain
  obtain ⟨hterm,hfirst,_⟩ := FlatBoard.secant_balance h hi hr he fr w.start d p₀ hd hp₀ hfil hend
    w.large s.bound w.cost hp s.high hs (secantJet_kinetic p z c k i r hp hw) hg hgain
    w.scale w.small w.length w.jump w.trial
  have hmass : cellMassSpeed L N J (arcSize N p z k/N) f r := by
    refine massWeight_speed hp s.low hs w.slack ?_
    change |-e₀.1*(Tangent.Radii.radius L L θ 0)^2| ≤ _ at hfirst
    rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (Tangent.Radii.radius L L θ 0))] at hfirst
    change massWeight L * |e₀.1| ≤ _
    exact (mul_le_mul_of_nonneg_right (massWeight_start p₀.grid.fit) (abs_nonneg _)).trans
      (by linarith only [hfirst])
  have hy : -N/100 ≤ -(2*β)*L := by
    linarith only [mul_le_mul_of_nonneg_right hb v.pos.le,s.high,hp]
  exact ⟨s.low,s.high,by linarith only [s.low],hy,⟨hin.trusted,rfl,hin.bound⟩,hsafe,fr,hf hr,hs,ha,hmass,hg,
    (e.matrix_close hr₀).trans s.opening.rates.range,safe_kinetic_size hp s.low hsafe,
    by rw [mul_assoc]; exact hterm,
    secant_size_le e s.opening.rates.small s.strip.region.small hp s.high hi⟩

end Gauge
end Critical.Shield.Method.Vary
