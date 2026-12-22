import Critical.ShortLiftEst
import Critical.ShortProbeArc

/-! Identification of the screened inverse at the requested radius
with the one read on the finite tape. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000


open Trajectory.FirstContact

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a₁ w : ℝ} {b : Record.Band φ W N D ξ a₁}
  (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

theorem lift_eq (ha : reference b.p = a z) (ω : Ω × ℝ) :
    (y.lift hw h₁ z ω : UnitTorusL2) = y.G ω (Probe.liftSource hw z) := by
  let v : UnitTorusDomain := ⟨ψ hw h₁ z,ψ_domain hw h₁ z⟩
  have hh : y.T ω v = Probe.liftSource hw z + y.U ω (v:UnitTorusL2) := by
    rw [y.apply,ha,← Probe.lift_source hw z h₁]
    rfl
  change (v:UnitTorusL2) - y.G ω (y.U ω (v:UnitTorusL2)) = _
  rw [sub_eq_iff_eq_add,← map_add,← hh,(y.inverse ω).inverse_apply]

end Critical.ShortTest.ShortAt

namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory ShortTest
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {c B L : ℝ} (d : LocalPlan c) (q : Plan d.s.β) (m : Method q.setup)
  {j : ℕ} (p : Record.Point (scale j) L)
  (h : Available W φ d q m p B) (hv : RecordValid d q p)
  (ha : RecordBound W φ d q m p B)
  (r : Mesh q.setup (scale j) (micro (L+1) B p.i))
  (hp : Record.Parameters φ (Seed.copy W 0) p d.s.β d.s.β)


open Alarm ShortAt Alarm.Mass Trajectory.FirstContact Topology


open HeatVectors

theorem short_lift_arc (hd : d.s.β ≤ 10*q.δ)
    {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) {k : ℕ} (hk : r.Holds w k)
    (z : Record.Box) (hz : reference p = a z) (ω : Space Ω) :
    let y := m.shortObservation W φ d q p h hv ha r hp hw hk
    ∃ (l : Contact (Tape k) d.s.β) (v : Tape k),
      l.a = a z ∧ l.S = w^2 ∧ Decay.Prepared (l.b.V v) w heatCost ∧
      (y.lift hw h₁ z ω : UnitTorusL2) = l.G v (Probe.liftSource hw z) := by
  intro y
  let u := r.onArc hk.1.le (short_log d q p r hw hk)
  let ht := h.range.grid.fits
  let l := m.tapeContact W φ q p r h.layers.1 ht (principal_of_valid d q p hv) hd u k
  let v := m.data W φ p.i r k ω
  have hs : l.S = w^2 := time_eq hw
  have h₀ : Decay.Prepared (l.b.V v) (Real.sqrt l.S) heatCost :=
    m.prepared_tape W φ q p r h.layers.1 ht (principal_of_valid d q p hv) hd u k v
  rw [hs,Real.sqrt_sq hw.le] at h₀
  refine ⟨l,v,hz,hs,h₀,?_⟩
  have he : l.b.V v = y.U ω := by
    let d' := p.kinetic
    let a' := Readout.reference p
    let hn := h.layers.1.good.2.1.1
    change (m.startAt p.i r B p.c d' a' hn k k).V v =
      (m.live W φ p.i r B p.c d' a' hn k).start.V ω
    unfold v
    generalize k = j'
    cases j' with
    | zero => rfl
    | succ k =>
      exact m.same_potential W φ p.i r B p.c d' a' hn (k+1) ω k (Nat.le_succ k) (fun _ => true)
  have he' : l.T v = y.T ω := by
    apply LinearMap.ext
    intro t
    rw [Contact.T,RealAxis.HeatSymbol.screened_apply,Sample.apply,l.principal,he,y.apply,
      add_right_comm]
    rfl
  have hT := l.inverse v
  rw [he'] at hT
  rw [y.lift_eq hw h₁ z hz,(y.inverse ω).unique hT]

end Critical.Shield.Method
