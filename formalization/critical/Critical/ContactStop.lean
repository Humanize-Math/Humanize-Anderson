import Critical.ContactRadius
import Critical.ContactStart
import Critical.StayInterior

/-! A realized stopped comparison. All stochastic cell charges
have been eliminated. Only the activations strictly before the stop
are used. -/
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

variable (u : SectionAt r) (f : UnitTorusL2)
  (basis : m.ReadyBasis φ (L+1) B)
  (a : m.ContactRange W φ q f K (L+1) B N p.i)
  (hp : Principal p.kinetic) (hd : β ≤ 10*q.δ)
  (hf : Trajectory.RealProbe f) (hK : q.setup.loss.K ≤ K)

def PrefixSafe (x : ℝ) : Prop :=
  |x| ≤ 2*β/1000 ∧
  ∀ k < u.k, m.prefixAlarm W φ q p r x h.good.2.1.1 k

def stopAt {x : ℝ} (ha : m.PrefixSafe W φ q p r h u x) :
    Stopped p φ (Seed.copy W 0)
      (m.physicalContact W φ q p r h u a.grid.fits hp hd) f K where
  m := u.k
  cells k := (r.tiles k).n
  layer := m.reached W φ q p r h
  bad := exceptionSet W φ p B
  meas := exception_measurable W φ p B
  rare := exception_bound W φ q p h
  initial := ae_of_all _ fun z => m.reached_start W φ q p r h z
  join k _ := m.reached_join W φ q p r h k
  last := rfl
  count := (Nat.cast_le.mpr u.stop).trans (r.count.trans
    (mul_le_mul_of_nonneg_right hK (zero_le_one.trans a.start)))
  sites k hk := m.reached_sites W φ q p r h f _ basis a hp hf
    (matrix_profile p.G (matrixCube_of_upper p.symm p.cube) u.s)
    k (hk.trans_le u.stop) ha.1 (ha.2 k hk)

end Critical.Shield.Method
