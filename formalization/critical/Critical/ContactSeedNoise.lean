import Critical.ContactSeedClipping
import Critical.ContactSurveyAnchors
import FixedMass.PhysicalInitialGaussianCumulants
import FixedMass.PhysicalInitialCumulantNear
import FixedMass.PhysicalCumulantJumpPointwise

/-! Initial linear and clipping slots on the same resampled field.
Their joint distribution is computed before taking cumulants. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Scan
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {n : ℕ}

variable (i : Cutoff) {t : ℝ} (ht : 0 < t) (u : UnitTorus × UnitTorus)

def rawEntry (f : FieldSample) := physicalHeatSmoothedKernel ht
  (torusMultiplication (rawPotential i.strength i.ε f)) u

def clipEntry (B : ℝ) (f : FieldSample) := physicalHeatSmoothedKernel ht
  (torusMultiplication (clampedPotential B i.strength i.ε f - rawPotential i.strength i.ε f)) u

theorem raw_cont : Continuous (rawPotential i.strength i.ε) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact Complex.continuous_ofReal.comp
    (continuous_const.mul (Complex.continuous_re.comp continuous_eval))

theorem clamp_cont (B : ℝ) : Continuous (clampedPotential B i.strength i.ε) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min
    (continuous_const.mul (Complex.continuous_re.comp continuous_eval))))

theorem raw_meas : Measurable (rawEntry i ht u) := by
  have he := torusMultiplicationCLM.continuous.comp (raw_cont i)
  exact measurable_kernelPair (fun f => he.measurable.apply_continuousLinearMap f)
    (physicalHeatVector ht u.1) (physicalHeatVector ht u.2)

theorem clip_meas (B : ℝ) : Measurable (clipEntry i ht u B) := by
  have he := torusMultiplicationCLM.continuous.comp ((clamp_cont i B).sub (raw_cont i))
  exact measurable_kernelPair (fun f => he.measurable.apply_continuousLinearMap f)
    (physicalHeatVector ht u.1) (physicalHeatVector ht u.2)

theorem resampled_norm {F : FieldSample → ℂ} (h : Measurable F) (n : ℕ) :
    eLpNorm (F ∘ Resampling.field φ W i) n (normalProduct P : Measure (Ω × ℝ)) =
    eLpNorm (F ∘ φ.sample W i.ε) n (P : Measure Ω) := by
  have he : IdentDistrib (Resampling.field φ W i) (φ.sample W i.ε)
      (normalProduct P : Measure (Ω × ℝ)) (P : Measure Ω) :=
    ⟨(Resampling.field_measurable φ W i).aemeasurable,(φ.measurable_sample W _).aemeasurable,
      Resampling.field_law φ W i⟩
  exact (he.comp h).eLpNorm_eq n

theorem raw_zero (hn : 3 ≤ n) (p : Fin n → UnitTorus × UnitTorus) :
    uvOrderedCumulant (normalProduct P : Measure (Ω × ℝ))
      (fun j => rawEntry i ht (p j) ∘ Resampling.field φ W i) = 0 := by
  have hm : MeasurePreserving (Resampling.field φ W i)
      (normalProduct P : Measure (Ω × ℝ)) ((P : Measure Ω).map (φ.sample W i.ε)) :=
    ⟨Resampling.field_measurable φ W i,Resampling.field_law φ W i⟩
  have hs : MeasurePreserving (φ.sample W i.ε) (P : Measure Ω) ((P : Measure Ω).map (φ.sample W i.ε)) :=
    ⟨φ.measurable_sample W _,rfl⟩
  rw [uvOrderedCumulant_comp_measurePreserving hm _ (fun j => raw_meas i ht (p j)),
    ← uvOrderedCumulant_comp_measurePreserving hs _ (fun j => raw_meas i ht (p j))]
  refine Eq.trans ?_ (physicalInitialLinearHeatCumulant_eq_zero φ W i.positive ht
    (coupling i.strength i.ε) (⟨0,by omega⟩ : Fin n) (fun j => (p j).1) (fun j => (p j).2)
      (by rw [Fintype.card_fin]; exact hn))
  congr 1
  funext j z
  rw [Function.comp_apply,rawEntry,← φ.rawPotential_sample_eq_smul]
  exact (physicalHeatSmoothedKernel_rawPotential_re_eq ht i.strength i.ε
    (φ.sample W i.ε z) (p j).1 (p j).2).symm

end Critical.Shield.Alarm.OffBall.Source.Boot
