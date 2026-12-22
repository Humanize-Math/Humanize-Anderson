import Critical.AlarmHalfInitial
import Critical.StripReady

/-! Recover the open mass bound at every point satisfying the closed
tests, before invoking any first-contact estimate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure Loose (β J N : ℝ) (x : State) : Prop extends Trajectory.Body.Inside N x where
  bound : |x.1-1| ≤ J*x.2.1^2/(Real.exp (-N))^2
  clock : |Trajectory.Body.clock x/N-1| ≤ 2*β/1000
  small : ‖kinetic x‖ ≤ 1/Real.sqrt N

theorem Loose.principal (h : Loose β J N x) (hp : 0 < N) (hn : 256 ≤ N) :
    Principal (record hp x).kinetic := by
  apply recorded_principal
  rw [(values hp x h.toInside).2.2]
  apply cube
  exact h.small.trans (one_div_le_one_div_of_le (by norm_num)
    (Real.le_sqrt_of_sq_le (by linarith)))

def massPrice (φ : UnitTorusMollifier) (B R : ℝ) :=
  massLimit (2+1) B (5*R) φ.exists_initialNoiseTest_scale.choose

theorem Gauge.recover (s : Gauge W φ m B N) (hx : Loose β J N x)
    (he : 2*(φ.radius+3) < Real.exp N) (hj : massPrice φ B R < J)
    (hs : Through (s.sample x) P y R) (hface : Face (s.sample x) y j) :
    Trajectory.Body.Safe β J N x := by
  let p := record s.pos x
  let r := s.mesh x
  have hp := hx.principal s.pos s.large
  have h₀ : (s.sample x).r.logPoint 0 ≤ y :=
    ((s.sample x).r.logPoint_mono (Nat.zero_le _)).trans hface.inside.1
  have hi : |m.track W φ q p r (s.start x) 0 (r.logPoint 0)| ≤ 5*R*p.g^2 := by
    let ξ := p.i.y*Real.sqrt p.G.det/p.i.length - 1
    rw [m.track_supply W φ q p r (s.start x) (s.fits_at x) hp s.step ξ
      (Nat.zero_le _) (r.arc_left 0)]
    exact hs 0 (Nat.zero_le _) _ ((s.sample x).r.arc_left 0) h₀
  have h' : 2*(φ.radius+3) < Real.exp p.i.length := by rw [p.size.length]; exact he
  rw [show Real.exp p.i.length = 1/p.i.ε from Real.exp_log (one_div_pos.mpr p.i.positive),
    lt_div_iff₀ p.i.positive,mul_comm] at h'
  have hD := φ.exists_initialNoiseTest_scale.choose_spec.2 _ p.i.positive h'
  have hh : |p.c-1| < J*p.g^2/p.i.ε^2 :=
    (m.recover_mass W φ q p r (s.start x) (s.fits_at x) hp s.step hD hi).trans_lt
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hj (sq_pos_of_pos p.g_positive))
        (sq_pos_of_pos p.i.positive))
  obtain ⟨hc,hg,_⟩ := values s.pos x hx.toInside
  unfold p at hh
  rw [hc,hg,record_scale] at hh
  exact ⟨hx.toInside,hh,hx.clock,hx.small⟩

end Critical.Shield.Method.Vary
