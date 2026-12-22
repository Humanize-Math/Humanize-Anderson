import PaperAlignment.VaryEndpointMeterActive
import PaperAlignment.VaryEndpointMarks
import Critical.TransitScanRecover

/-! A bounded diagonal observation forces the reading on a single record.
The same rule applies at the initial sweep and after a matrix strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyMeterDoorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 660000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


open Trajectory.Chart
variable {rates : Contact.Rates} {w : PAM4D.Grid 4 → ℂ} {ε : ℝ}

/-- The output to be used at one observation, including the initial one. -/
def ReadOn (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R A H N : ℝ)
    (r : Rules) (w : PAM4D.Grid 4 → ℂ) (ε : ℝ) : Prop :=
  ∀ {k : ℕ}, Vary.Control W φ m 2 B J R A k → scale k ≤ N →
    ∀ (s : Gauge W φ m B N) {x : State} {ξ : ℝ},
      |ξ| ≤ H → Balanced ξ r.accumulated r.δ N N x → Trajectory.Body.Safe β J N x →
      ε ≤ probeTest (stateLaw W φ N x) MatrixProbe.diag w →
      |reading (s.sample x) P R A| ≤ R

theorem read_on (m : Method q.setup) (r : Rules) (B J H : ℝ)
    {A R : ℝ} (hR : 0 < R) (hβ : β ≤ 1) (hA : 6*R ≤ A)
    (hH : rates.height φ (β/2/2) (Outer.threshold φ+1) + 1 ≤ R)
    (hm : m.Profiles)
    (ha : ∀ᶠ N in atTop, ∀ p : Record.Point N 2,
      |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*(β/2/2)/1000 →
      matrixCube p.G (1/Real.sqrt p.i.length) →
      ε ≤ probeTest (p.law φ (Seed.copy W 0)) MatrixProbe.diag w →
      |p.c-1| < (Outer.threshold φ+1)*p.g^2/p.i.ε^2 ∧
        ActivePoint φ W q.half.half m.half.half B (Outer.threshold φ+1) rates p) :
    ∀ᶠ N in atTop, ReadOn W φ m B J R A H N r w ε := by
  have hc := relative_clock (show 0 < 2*(β/2/2)/1000 by have := q.beta; positivity)
    (clockCost r.accumulated r.δ + H)
  filter_upwards [hc,ha,scan_jumps W φ m B hm] with N hN hactive hj
  intro k ctrl hk g x ξ hξ hbal hx htest
  have hn := g.large
  have hr := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hn] : 1 ≤ N)
    (neg_nonpos.mpr r.power.le)
  have hc := hbal.tuned.trans (mul_le_of_le_one_right (clockCost_pos r.positive r.power).le hr)
  have hd := abs_sub_le (deviation N x) ξ 0
  rw [sub_zero,sub_zero] at hd
  have ht := hN _ (hx.clock_lower hβ (by linarith only [hn])) (hd.trans (add_le_add hc hξ))
  obtain ⟨_,_,hG⟩ := values g.pos x hx.toInside
  rw [stateLaw,dif_pos g.pos] at htest
  refine g.scan_reading hR hH hA ctrl rfl hk hj hx g.pos
    (hactive (record g.pos x) ?_ ?_ htest).2
  · rw [record_length,hG,clock_eq _ _ hx.toInside]
    exact ht
  · rw [record_length,hG]
    exact cube x hx.small

private theorem meter_sample_eq (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup) (B : ℝ)
    (p p' : Record.Point N 2)
    (r : Mesh q.setup N (micro (2+1) B p.i))
    (r' : Mesh q.setup N (micro (2+1) B p'.i))
    (h : Start φ (Seed.copy W 0) q.setup (2+1) B N p.i)
    (h' : Start φ (Seed.copy W 0) q.setup (2+1) B N p'.i)
    (hi : p.i = p'.i) (hg : p.G = p'.G) (hk : r.k = r'.k) (ht : r.t = r'.t) (c : ℝ) :
    course W φ q m p r h c = course W φ q m p' r' h' c := by
  cases p
  cases p'
  cases hi
  cases hg
  cases r
  cases r'
  cases hk
  cases ht
  rfl


namespace Walk
variable {p : Walk W m B f b k} {z : ℝ} (h : p.Control J A H r)
include h

theorem Control.meter_start (hz : z ∈ Shooting.points (b.ends f.i))
    (hs : Trajectory.Body.Safe β J f.i.length (f.body z))
    (hr : ReadOn W φ m B J b.B A H f.i.length r w ε)
    (htest : ε ≤ probeTest (f.law φ W z) MatrixProbe.diag w) :
    |(p.plan A).F 0 z| ≤ b.B := by
  obtain ⟨s,_⟩ := h.begins
  obtain ⟨t,h',he⟩ := h.measured
  obtain ⟨v,hv'⟩ := s.adjust f.initial t
  have heq : v.sample (f.body z) = course W φ q m f.initial t h' z := by
    obtain ⟨hz',_,hG⟩ := values v.pos _ hs.toInside
    rw [Gauge.sample,hz']
    exact meter_sample_eq W φ q m B (record v.pos (f.body z)) f.initial (v.mesh (f.body z))
      t (v.start (f.body z)) h' (f.cut hs.toInside)
      (hG.trans (f.body_matrix z)) (hv' (f.body z)).1 (hv' (f.body z)).2 z
  change |p.start.F z| ≤ b.B
  rw [(he z hz).2.1,← heq]
  have hk := (scale_mono h.last.le).trans (f.i.dyadic h.length).1
  apply hr h.radial hk v h.clock (f.body_balanced r.positive r.power h.matrix _) hs
  rw [stateLaw,dif_pos f.i.length_pos,f.record_law _ _ hs.toInside,
    VaryEndpoint.Frame.law,copied_law]
  exact htest

theorem Control.meter_next (hn : n < f.i.last+1-k) (hs : p.Stem J A r n z)
    (hr : ReadOn W φ m B J b.B A H (f.i.stopLength (n+1)) r w ε)
    (htest : ε ≤ probeTest (stateLaw W φ (f.i.stopLength (n+1)) (p.state (n+1) z))
      MatrixProbe.diag w) :
    |(p.plan A).F (n+1) z| ≤ b.B := by
  obtain ⟨hb,hx,_⟩ := h.land hn hs
  change |reading (p.obs n z) P b.B A| ≤ b.B
  rw [p.at_step hn, Function.comp_apply]
  exact hr h.radial (f.i.stop_lower h.length h.last hn) _ h.clock hb hx htest

end Walk
end Critical.Shield.Method.Vary.MatrixStart
