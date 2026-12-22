import Critical.ContactMovement
import Critical.ContactReplay
import Critical.ContactStop

/-! Stationarity of the stopped path. A single coupling at the
final tape length accounts for every previous decision. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (u : SectionAt r) (f : UnitTorusL2)
  (basis : m.ReadyBasis φ (L+1) B)
  (a : m.ContactRange W φ q f K (L+1) B N p.i)
  (hp : Principal p.kinetic) (hd : β ≤ 10*q.δ)
  (hf : Trajectory.RealProbe f) (hK : q.setup.loss.K ≤ K)

  (hm : MovingProbes m)

include hm in
theorem stop_shifts {x : ℝ} (ha : m.PrefixSafe W φ q p r h u x) :
    (m.stopAt W φ q p r h u f basis a hp hd hf hK ha).Shifts := by
  refine ⟨fun k _ z => χ_shift (r.t (k+1)) z,fun z => ?_⟩
  obtain ⟨π,h₁,h₂,hπ⟩ := m.coupled_tape W φ p.i r u.k z
  refine ⟨π,h₁,h₂,?_⟩
  let T := m.data W φ p.i r u.k
  let hn := h.good.2.1.1
  let d := p.kinetic
  let D := Readout.reference p
  have ht : Transports z d.D d.D := transport_matrix (matrixCube_of_upper p.symm p.cube) z
  filter_upwards [hπ] with w hw
  change move z (T (restore W w.1)) = T (restore W w.2) at hw
  constructor
  · intro v
    have hv : p.translateDomain z v = relocate z v := by
      apply Subtype.ext
      rw [p.translateDomain_coe,relocate_coe]
    let b := m.startAt p.i r B p.c d D hn u.k 0
    have H (l : ℕ → Ω) : b.A (T (restore W l)) = (m.reached W φ q p r h 0).start.A l :=
      m.same_start W φ p.i r B p.c d D hn u.k 0 (Nat.zero_le _) _
    change (m.reached W φ q p r h 0).start.A w.2 _ =
      torusTranslationIsometry z ((m.reached W φ q p r h 0).start.A w.1 v)
    rw [hv,← H,← H,← hw]
    exact (hm.replay r D hn u.k p.i B p.c d z (T (restore W w.1)) ht 0).2 v
  · intro k hk
    let l := m.staged p.i r B p.c d D hn u.k k
    let e : Cells.Mask (r.tiles k).n := fun _ => true
    have H (v : ℕ → Ω) : l.K e (T (restore W v)) = (m.reached W φ q p r h k).K e v :=
      m.full_replay W φ p.i r B p.c d D hn u.k (k := k) (Nat.le_of_lt hk) _
    change (m.reached W φ q p r h k).K e w.2 =
      torusTranslateOperator z ((m.reached W φ q p r h k).K e w.1)
    rw [← H,← H,← hw]
    exact m.replay_shift p.i r B p.c d D hn u.k z (T (restore W w.1)) k hm ht

end Critical.Shield.Method
