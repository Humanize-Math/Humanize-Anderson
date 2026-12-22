import Critical.JointScanOdd
import Critical.JointScanCenteredPrice

/-! Outside the global clipping event, the initial difference is the
centered quadratic correction. The deterministic counterterm cancels
exactly under centering. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Decay
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 272000


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {p : Course (Space Ω) m}

variable {α : ℝ}

theorem centered_add {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {F G : Z → ℝ} (hf : Integrable F μ) (hg : Integrable G μ) (he : (∫ z, G z ∂μ) = 0)
    (b : ℝ) (z : Z) :
    centeredKernelStatistic μ (fun u => F u + -(G u - b)) z =
      centeredKernelStatistic μ F z - G z := by
  unfold centeredKernelStatistic
  have hi : Integrable (fun u => -(G u - b)) μ := (hg.sub (integrable_const b)).neg
  rw [integral_add hf hi,integral_neg,
    integral_sub hg (integrable_const b),he,integral_const,measureReal_univ_eq_one,one_smul]
  ring

theorem centered_pair (h : v.p.Born W φ L B c) (F G : UnitTorusL2)
    (z : Space Ω) (hz : z ∉ changed φ (Seed.copy W 0) B v.p.i) :
    let T := v.time • Flux.pair F G
    centeredKernelStatistic (supply P) (fun u => T (first v u)) z =
      centeredKernelStatistic (supply P) (fun u => T ((full v).field 0 (start v) u)) z -
        T (Scan.raw W φ v z) := by
  intro T
  let V := (full v).field 0 (start v)
  let Y := field (Seed.copy W 0) φ v.p.i B
  let J := T.comp (torusMultiplicationCLM.restrictScalars ℝ)
  let b := J (ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ))
  have hi : Integrable (fun u => T (V u)) (supply P) := by
    obtain ⟨C,hC,hb⟩ := (full v).bounded h.origin (Nat.zero_le _)
    have hm : Measurable (fun u => T (V u)) := measurable_const.mul
      (Complex.continuous_re.measurable.comp ((innerSL ℂ F).measurable.comp
        ((full v).measurable_field h.origin.regular (Nat.zero_le _) (start_region v) G)))
    refine (integrable_const (‖T‖*C)).mono' hm.aestronglyMeasurable ?_
    filter_upwards with u
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb _ (start_region v) u).1 (norm_nonneg _))
  have hj : Integrable Y (supply P) := field_int (Seed.copy W 0) φ v.p.i h.origin.start.hb.le
  have he : (∫ u, J (Y u) ∂supply P) = 0 := by
    rw [J.integral_comp_comm hj,show (∫ u, Y u ∂supply P) = 0 from
      field_zero (Seed.copy W 0) φ v.p.i h.origin.start.hb.le,map_zero]
  have hu (u) : T (first v u) = T (V u) + -(J (Y u) - b) := by
    rw [first,(multiplier h u).2,map_add,map_neg]
    exact congrArg (T (V u) + ·) (congrArg Neg.neg
      (map_sub J (Y u) (ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ))))
  have hz' : J (Y z) = T (Scan.raw W φ v z) := by
    have hh : Y z = rawPotential v.p.i.strength v.p.i.ε (Resampling.field φ (Seed.copy W 0) v.p.i z) :=
      Classical.byContradiction hz
    rw [hh]
    rfl
  simp_rw [hu]
  rw [← hz']
  exact centered_add hi (J.integrable_comp hj) he b z

theorem initial_eq (hα : 0 < α) (h : v.p.Born W φ L B c)
    (j : ℕ) (f g : EuclideanRealL2) (z : Space Ω)
    (hz : z ∉ changed φ (Seed.copy W 0) B v.p.i) :
    Scan.initial W φ hα v j f g z = centered hα v j f g z :=
  (centered_pair h (Flux.input v j hα z f) (Flux.input v j hα z g) z hz).symm

end Critical.Shield.Alarm.OffBall.Source.Boot
