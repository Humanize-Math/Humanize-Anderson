import Critical.ShortLocalRows

/-! The two physical inverse operators, as opposed merely to their
matrix elements, coincide with those of the corresponding tape. -/
noncomputable section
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

theorem short_inverse_tape (hd : d.s.β ≤ 10*q.δ)
    {w : ℝ} (hw : 0 < w) {k : ℕ} (hk : r.Holds w k)
    (z : Record.Box) (hz : reference p = a z) (ω : Space Ω) :
    let y := m.shortObservation W φ d q p h hv ha r hp hw hk
    ∃ (l : Contact (Tape k) d.s.β) (v : Tape k),
      l.a = a z ∧ l.S = w^2 ∧ Decay.Prepared (l.b.V v) w heatCost ∧
      y.G ω = l.G v := by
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
  exact (y.inverse ω).unique hT

end Critical.Shield.Method
