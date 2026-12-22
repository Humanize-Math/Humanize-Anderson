import Critical.AnnulusBallRadius
import Critical.AnnulusFreeMesh

/-! The local mesoscopic estimates with the actual raw white noises.
Only the observation field changes with the region. All probabilities
use the original independent tape. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory ProbabilityTheory
open scoped FixedMass
local instance annularFreeRawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def regions {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    Critical.Tangent.FreeSum.Regions UnitTorus (Seed.product P : Measure (ℕ → Ω)) where
  info := fun U => (rawInfo W U).space
  mono := fun _ _ h => rawInfo_mono h
  sep := fun {_ _} hd => (IndepFun_iff _ _ _).mp (rawRead_indep W hd)

end Critical.Shield.Alarm.OffBall
