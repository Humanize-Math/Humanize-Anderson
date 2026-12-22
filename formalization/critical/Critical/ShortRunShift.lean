import Critical.ShortExperiment

/-! On the enlarged sample space used for the short test, translating
all decisions amounts to one coupling of the physical tapes. -/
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


open Alarm
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem experiment_shift (hm : MovingProbes m) :
    ShiftLayers (experiment W φ d q m p h hv ha r hp) := by
  refine ⟨fun k _ z => χ_shift (r.t (k+1)) z,fun z => ?_⟩
  let T := m.data W φ p.i r r.k
  have ht : Measurable T := m.data_measurable W φ p.i r r.k
  obtain ⟨π,h₁,h₂,hπ⟩ := Sampling.couple (law P : Measure (Space Ω)) ht
    (Alarm.tape_preserving W φ p.i m r r.k z)
    (measurableSet_eq_fun measurable_fst (ht.comp measurable_snd))
  refine ⟨π,h₁,h₂,?_⟩
  let hn := h.layers.1.good.2.1.1
  let d := p.kinetic
  let D := Readout.reference p
  have ht : Transports z d.D d.D := transport_matrix (matrixCube_of_upper p.symm p.cube) z
  filter_upwards [hπ] with w hw
  change move z (T w.1) = T w.2 at hw
  constructor
  · intro v
    have hv : p.translateDomain z v = relocate z v := by
      apply Subtype.ext
      rw [p.translateDomain_coe,relocate_coe]
    let b := m.startAt p.i r B p.c d D hn r.k 0
    have H (l : Space Ω) : b.A (T l) = (m.live W φ p.i r B p.c d D hn 0).start.A l :=
      m.same_start W φ p.i r B p.c d D hn r.k 0 (Nat.zero_le _) _
    change (m.live W φ p.i r B p.c d D hn 0).start.A w.2 (p.translateDomain z v) =
      torusTranslationIsometry z ((m.live W φ p.i r B p.c d D hn 0).start.A w.1 v)
    rw [hv,← H,← H,← hw]
    exact (hm.replay r D hn r.k p.i B p.c d z (T w.1) ht 0).2 v
  · intro k hk
    change k < r.k at hk
    let l := m.staged p.i r B p.c d D hn r.k k
    let e : Cells.Mask (r.tiles k).n := fun _ => true
    have H (v : Space Ω) : l.K e (T v) = (m.live W φ p.i r B p.c d D hn k).K e v :=
      m.full_replay W φ p.i r B p.c d D hn r.k (k := k) (Nat.le_of_lt hk) _
    change (m.live W φ p.i r B p.c d D hn k).K e w.2 =
      torusTranslateOperator z ((m.live W φ p.i r B p.c d D hn k).K e w.1)
    rw [← H,← H,← hw]
    exact m.replay_shift p.i r B p.c d D hn r.k z (T w.1) k hm ht

end Critical.Shield.Method
