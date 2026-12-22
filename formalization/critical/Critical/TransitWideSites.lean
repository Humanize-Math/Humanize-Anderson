import Critical.TransitWideViews
import Critical.MeterGateSite

/-! Any extra observation on the half or quarter mesh gives a site
of the original process. The time gap absorbs the change of schedule. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitWideSitesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x



open Trajectory (activeStrip stateBox velocities)
open Trajectory.Chart (moveCost)
variable {n : ℕ} {w : Input} {C α : ℝ}

theorem Site.wide_earlier (h : Site W φ m.half B J R (max N (n:ℝ)) L n w)
    (htop : -w.1 ≤ 2*N) (hl : L ≤ 8/3*N)
    (he : GateWindow W φ m B J R N) (hn : 15 ≤ β*N)
    (v : Gauge W φ m B (-w.1))
    (hv : Trajectory.Body.Safe β J (-w.1) w.2.1 → ∃ T, Inward (v.sample w.2.1) P R T) :
    Site W φ m B J R N (2*N) n w := by
  obtain ⟨g,j,hj⟩ := h.gauge
  have hx : Trajectory.Body.Safe β J (-w.1) w.2.1 :=
    ⟨hj.valid.toInside,hj.valid.bound,by linarith only [hj.valid.clock,q.beta],hj.valid.small⟩
  have hb := (le_max_left _ _).trans h.bottom
  obtain ⟨_,hi⟩ := hv hx
  obtain ⟨U,hu⟩ := he.inward hb hj.valid g
  obtain ⟨i,hi'⟩ := v.face hx he.short htop (mul_le_mul_of_nonneg_left hb (by norm_num))
  have ht : 10 ≤ -(β/2)*L - -β*(2*N) := by
    linarith only [hn,mul_le_mul_of_nonneg_left hl q.beta.le]
  have hc := (v.mate g w.2.1).through_early hi hu (Half.steps (v.valid hx).origin) hj.cap hj.face ht
  exact ⟨h.range,hb,htop,le_rfl,h.close,v,i,hx,hc,hi'⟩

def WideSites (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) : Prop :=
  ∀ {w : Input} {n : ℕ} {L : ℝ}, -w.1 ≤ 2*N → L ≤ 8/3*N →
    (Site W φ m.half B J R (max N (n:ℝ)) L n w ∨
      Site W φ m.half.half B J R (max N (n:ℝ)) L n w) →
    Site W φ m B J R N (2*N) n w

theorem wide_sites (hw : ∀ᶠ N in atTop, GateWindow W φ m B J R N)
    (hw' : ∀ᶠ N in atTop, GateWindow W φ m.half B J R N)
    (hG : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hg : ∀ᶠ N in atTop, Gain W φ m B J R A N r) :
    ∀ᶠ N in atTop, WideSites W φ m B J R N := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp hG
  filter_upwards [hw,hw',hg,shared_sites hw hG hg,eventually_ge_atTop T,
    eventually_ge_atTop (30/β)] with N he he' h hsite hh hn
  intro w n L hl hu hs
  have ht' := (div_le_iff₀' q.beta).mp hn
  rcases hs with hs|hs
  · have hb := (le_max_left _ _).trans hs.bottom
    obtain ⟨v⟩ := ht _ (hh.trans hb)
    exact hs.wide_earlier hl hu he (by linarith only [ht']) v
      (fun hx => ⟨_,h.inward v hb hx⟩)
  have hb := (le_max_left _ _).trans hs.bottom
  obtain ⟨v⟩ := he.have_gauges _ hb
  exact hsite (hs.wide_earlier hl hu he' (by linarith only [ht']) v
    (fun hx => he.inward hb hx v))

end Critical.Shield.Method.Vary
