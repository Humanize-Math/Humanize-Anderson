import Critical.AlarmFluxMixBump
import Critical.AlarmFluxMixEdge
import Critical.AlarmFluxMixHeat

/-! Resolve the outer measurement into the average of a source
column and a first-order residual. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Method Set Mass
open scoped ComplexConjugate ENNReal FixedMass Topology InnerProductSpace NNReal
local instance AlarmFluxMixProjectInstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance AlarmFluxMixProjectInstTopo : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance AlarmFluxMixProjectInstIsPr : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {V U : Z → UnitTorusOperator}


variable {r w t x y b H A C : ℝ}

theorem bump_cont (ht : 0 < t) (l : UnitTorus) : Continuous (bump t l) :=
  (uvCompactTorusHeat4_continuous ht).comp (continuous_const.sub continuous_id)

theorem project (ht : 0 < t) (he : t + radiusTime x/8 = radiusTime y/8)
    (T : UnitTorusOperator) (p l : UnitTorus) :
    let w := Real.exp x
    let r := Real.exp y
    let F := raw (Force.eighth x) T
    let g (a) := r^4 * bump t l a
    (↑(heatPoint y p l (w^2 • T)):ℂ) =
      ∫ a, ∫ b, (↑(g b*w^2):ℂ) * (F (a,b):ℂ) ∂volume ∂physicalHeatProbeMeasure t p := by
  intro w r F g
  letI := physicalHeatProbeMeasure_isProbability ht p
  letI := physicalHeatProbeMeasure_isProbability ht l
  let ν := (physicalHeatProbeMeasure t p).prod (physicalHeatProbeMeasure t l)
  have hc : Integrable (physicalHeatSmoothedKernel (Force.eighth x) T) ν :=
    (continuous_physicalHeatSmoothedKernel _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hf : Integrable (fun ab => F ab) ν :=
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hr : raw (Force.eighth y) T (p,l) = ∫ ab, F ab ∂ν := by
    change Complex.reCLM (physicalHeatSmoothedKernel (Force.eighth y) T (p,l)) = _
    rw [← physicalHeatSmoothedKernel_congr_time (add_pos ht (Force.eighth x)) _ he,
      physicalHeatSmoothedKernel_integral_probeMeasure ht (Force.eighth x),
      ← Complex.reCLM.integral_comp_comm hc]
    rfl
  rw [map_smul,smul_eq_mul,heatPoint_eq,hr,integral_prod _ hf,
    ← integral_const_mul,← integral_const_mul,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with a
  change (↑(w^2 * (r^4 * ∫ b, F (a,b) ∂volume.withDensity
    (fun b => ENNReal.ofReal (bump t l b)))):ℂ) = _
  rw [integral_withDensity_eq_integral_toReal_smul (bump_cont ht l).measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_const_mul,← integral_const_mul,
    ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with b
  rw [ENNReal.toReal_ofReal (show 0 ≤ bump t l b from periodHeat4Real_nonneg _ _ _),
    smul_eq_mul,← Complex.ofReal_mul]
  congr 1
  unfold g
  ring

theorem row_freeze (ν : Measure UnitTorus) [IsProbabilityMeasure ν]
    (hw : 0 < w) (hr : 0 < r) (ha : 0 ≤ A) (hh : 0 ≤ H)
    (hc : ∀ p : UnitTorus, (∫ l, dist p l * Source.edge b w p l) ≤ C*w^5)
    (F : Test) (hf : ∀ p l, |F (p,l)| ≤ H*w⁻¹^6*Source.edge b w p l)
    (g : UnitTorus → ℝ) (hg : Continuous g) (he : ∀ p l, |g l-g p| ≤ A * (dist p l/r)) :
    ‖(∫ p, ∫ l, (↑(g l*w^2):ℂ) * (F (p,l):ℂ) ∂volume ∂ν) -
      (∫ p, (↑(g p*w^2):ℂ) * readRow p F ∂ν)‖ ≤ A*H*C*(w/r) := by
  have hi : Integrable (fun ab : UnitTorus × UnitTorus =>
      (↑(g ab.2*w^2):ℂ) * (F ab:ℂ)) (ν.prod volume) :=
    (show Continuous (fun ab : UnitTorus × UnitTorus =>
      (↑(g ab.2*w^2):ℂ) * (F ab:ℂ)) by fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun ab : UnitTorus × UnitTorus =>
      (↑(g ab.1*w^2):ℂ) * (F ab:ℂ)) (ν.prod volume) :=
    (show Continuous (fun ab : UnitTorus × UnitTorus =>
      (↑(g ab.1*w^2):ℂ) * (F ab:ℂ)) by fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hk : Integrable (fun p => (↑(g p*w^2):ℂ) * readRow p F) ν := by
    unfold readRow
    simp_rw [← integral_const_mul]
    exact hj.integral_prod_left
  rw [← integral_sub hi.integral_prod_left hk]
  exact (norm_integral_le_of_norm_le (integrable_const _) (.of_forall fun p =>
    row_change hw hr ha hh p (hc p) F (hf p) g hg (he p))).trans_eq (by simp)

end Critical.Shield.Alarm.OffBall.Source.Mark

