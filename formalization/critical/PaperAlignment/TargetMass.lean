import PaperAlignment.TargetLift
import Critical.StripMass
import Critical.TransitFlatFace

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance targetMassFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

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


variable {u : ℝ} {a : Course (Space Ω) m} {x : State}

theorem target_reading (h : MeanPath.Interior a P R u)
    (hu : |u| < R) (ha : 5*R ≤ A) : reading a P R A = u := by
  have hr := (abs_nonneg _).trans_lt hu
  have he (l) (hl : l ≤ a.r.k) (t : ℝ) (ht : t ∈ a.r.arc l) :
      |heightAt a P l t| < A*a.i.variance :=
    (h.bound l hl t ht).trans_le (mul_le_mul_of_nonneg_right ha a.i.variance_pos.le)
  have hs : Stop a P (A*a.i.variance) a.r.k (a.r.logPoint a.r.k) :=
    ⟨le_rfl,a.r.arc_left _,fun i hi => he i hi.le,fun t ht _ => he _ le_rfl t ht,
      fun hh => (lt_irrefl _ hh).elim⟩
  rw [hs.reading_eq]
  change Cap.clip R (terminalValue a P) = u
  rw [← h.actual,Cap.clip,min_eq_right (by linarith [(abs_lt.mp hu).2]),
    max_eq_right (by linarith [(abs_lt.mp hu).1])]

theorem Region.target_interval (w : v.Region J R A D₀ T) (hx : Inside L x)
    (hk : ‖kinetic x‖ ≤ 1/Real.sqrt L) (h : MeanPath.Interior (v.sample x) P R u) :
    x.1 ∈ Ioo (low L T) (high L T) := by
  let s := v
  have he := w.large
  let p := record s.pos x
  let r := s.mesh x
  have hp : Principal p.kinetic := by
    apply recorded_principal
    rw [(values s.pos x hx).2.2]
    exact cube x (hk.trans (one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [s.large]))))
  have hi : |m.track W φ q p r (s.start x) 0 (r.logPoint 0)| ≤ 5*R*p.g^2 := by
    let ξ := p.i.y*Real.sqrt p.G.det/p.i.length - 1
    rw [m.track_supply W φ q p r (s.start x) (s.fits_at x) hp s.step ξ
      (Nat.zero_le _) (r.arc_left 0)]
    exact (h.bound 0 (Nat.zero_le _) _ ((s.sample x).r.arc_left 0)).le
  have h' : 2*(φ.radius+3) < Real.exp p.i.length := by rw [p.size.length]; exact he
  rw [show Real.exp p.i.length = 1/p.i.ε from Real.exp_log (one_div_pos.mpr p.i.positive),
    lt_div_iff₀ p.i.positive,mul_comm] at h'
  have hD := φ.exists_initialNoiseTest_scale.choose_spec.2 _ p.i.positive h'

  have hm := m.recover_mass W φ q p r (s.start x) (s.fits_at x) hp s.step hD hi
  change |p.c-1| ≤ massPrice φ B R*p.g^2/p.i.ε^2 at hm
  obtain ⟨hc,hg,_⟩ := values s.pos x hx
  unfold p at hm
  rw [hc,hg,record_scale] at hm
  have hc' := hm.trans_lt (Link.wide hx.strength s.pos w.price w.wide)
  rw [abs_lt] at hc'
  change x.1 ∈ Ioo (1-Link.width T L) (1+Link.width T L)
  constructor <;> linarith only [hc'.1,hc'.2]

end Gauge
end Critical.Shield.Method.Vary
