import Critical.AlarmConjugate
import Critical.LocalRefreshSample

/-! The conjugation identity on the common tape and on the
physical noise, with arbitrary partial insertions. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Seed
open scoped FixedMass ComplexConjugate InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {β N τ n : ℝ} {s : Setup β}
    (m : Method s) (i : Cutoff) (r : Mesh s N τ)
    (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j k : ℕ)

theorem startAt_real (ω : Tape j) (f : UnitTorusL2) :
    unitTorusL2Conjugation ((m.startAt i r B c d a hn j k).V ω f) =
      (m.startAt i r B c d a hn j k).V ω (unitTorusL2Conjugation f) :=
  ((m.replay r a j n).paint r hn (base i B c d j)).real_start r hn (base i B c d j)
    ω (PreservesReal.clip B i.strength i.ε (c-1) (ω 0)) k f

theorem staged_real (x : Cells.Mask (r.tiles k).n) (ω : Tape j) (f : UnitTorusL2) :
    unitTorusL2Conjugation (((m.staged i r B c d a hn j k).sample x).V ω f) =
      ((m.staged i r B c d a hn j k).sample x).V ω (unitTorusL2Conjugation f) :=
  ((m.replay r a j n).paint r hn (base i B c d j)).real_sample r hn (base i B c d j)
    ω (PreservesReal.clip B i.strength i.ε (c-1) (ω 0)) k x f

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)

theorem prior_real (ω : Space Ω) (f : UnitTorusL2) :
    unitTorusL2Conjugation ((m.prior W r a hn (original W φ i B c d) j).V ω f) =
      (m.prior W r a hn (original W φ i B c d) j).V ω (unitTorusL2Conjugation f) :=
  ((m.rule W r a n).paint r hn (original W φ i B c d)).real_start r hn (original W φ i B c d)
    ω (PreservesReal.clip B i.strength i.ε (c-1) (Resampling.field φ (Seed.copy W 0) i ω)) j f

end Critical.Shield.Method

