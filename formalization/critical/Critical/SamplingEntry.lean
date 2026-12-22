import Critical.SamplingAverages
import Critical.ScalarEvolution

/-! The prefix of the actual randomized mask process fulfills
all scalar site comparisons up to the observation radius. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 610000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N n L B : ℝ} {q : Plan β}
  (m : Method q.setup)


variable {i : Cutoff} {x c : ℝ} {G : KineticMatrix} {hG : matrixCube G (1/8)}

theorem earlier_tests
    (ha : Alarm.Numbers W φ m L B N i c x hG)
    (hb : m.EarlierAverages W φ L B N i c hG)
    (fit : Fits q.setup N ⌊i.length⌋₊ m.width.B)
    (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)) :
    let b := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
    let a := matrixHeat G hG
    let f := (m.rule W r a ⌊i.length⌋₊).paint r hn b
    EarlyTests (law P : Measure (Space Ω)) q i x b a r hn f := by
  intro b a f
  refine ⟨m.geometry W r hG hn b fit rfl (seed_commutes φ (Seed.copy W 0) B i c _),?_⟩
  intro j hj
  exact ⟨fun u => (measureReal_mono (m.alarms W r a hn b j u)).trans (ha hn r j hj u),
    hb hn r j hj⟩

end Critical.Shield.Method
