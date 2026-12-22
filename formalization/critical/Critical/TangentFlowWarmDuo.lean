import Critical.TangentFlowWarmCounter


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmDuoFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 512
open scoped ENNReal ContinuousMap
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {U V : Tap → Slot Ω} {X Y : Tap → Random Ω}

theorem continuous_sample {F : Tap → ℂ} (h : Represent F) :
    Continuous (fun z => F (sample z)) := by
  obtain ⟨f,hf⟩ := h
  simp only [hf]
  exact f.continuous

theorem continuous_cross [IsFiniteMeasure μ] (h : KernelRow (E:=Fiber) μ 1 X)
    (k : KernelRow (E:=Fiber) μ ∞ Y) :
    Continuous (fun z : Ends × Ends => avg μ (X (sample z.1)*Y (sample z.2))) := by
  obtain ⟨f,hf,hx⟩ := h
  obtain ⟨g,hg,hy⟩ := k
  let R (p : Ends × Ends) z := f z p.1 * g z p.2
  have hc : Continuous (fun p => ∫ z, R p z ∂μ) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have hb : Integrable (fun z => ‖f z‖ * ‖g z‖) μ :=
      (hf.norm.integrable le_rfl).mul_of_top_left hg.norm
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun x => ?_) (.of_forall fun x => .of_forall fun z => ?_) hb
        (.of_forall fun z => ?_)
    · exact ((sample x.1).comp_memLp' hf).aestronglyMeasurable.mul
        ((sample x.2).comp_memLp' hg).aestronglyMeasurable
    · unfold R
      rw [norm_mul]
      exact mul_le_mul ((f z).norm_coe_le_norm _) ((g z).norm_coe_le_norm _)
        (norm_nonneg _) (norm_nonneg _)
    · exact (((f z).continuous.comp continuous_fst).mul
        ((g z).continuous.comp continuous_snd)).continuousAt
  simp only [avg,Pi.mul_apply,hx,hy]
  exact hc

theorem continuous_cov [IsFiniteMeasure μ] (h : KernelRow (E:=Fiber) μ 1 X)
    (k : KernelRow (E:=Fiber) μ ∞ Y) :
    Continuous (fun z : Ends × Ends => pair μ (X (sample z.1)) (Y (sample z.2))) :=
  (continuous_cross h k).sub (((continuous_sample (h.represent le_rfl)).comp continuous_fst).mul
    ((continuous_sample (k.represent le_top)).comp continuous_snd))

def duo (μ : Measure Ω) (U V : Tap → Slot Ω) (z : Ends × Ends) :=
  d2 μ (U (sample z.1)) (V (sample z.2))

theorem continuous_duo [IsFiniteMeasure μ] (h : Line μ U) (k : Line μ V) :
    Continuous (duo μ U V) := by
  unfold duo d2
  simp_rw [pair_swap μ (U (sample _)).value]
  exact (continuous_cov h.one k.top).add ((continuous_cov k.one h.top).comp continuous_swap)

theorem line_duo [IsFiniteMeasure μ] (h : Line μ U) (k : Line μ V) (i j p q : I) :
    d2 μ (bands U i j) (bands V p q) =
      ∫ z, phase i j z.1 * (phase p q z.2 * duo μ U V z) ∂((ν).prod (ν)) := by
  have hc (r s : I) : Continuous (phase r s) :=
    (Complex.continuous_conj.comp ((continuous_unitTorusOperatorModeFn r).comp continuous_fst)).mul
      ((continuous_unitTorusOperatorModeFn s).comp continuous_snd)
  have he : Continuous (fun z : Ends × Ends => phase i j z.1 * (phase p q z.2 * duo μ U V z)) :=
    ((hc i j).comp continuous_fst).mul
      (((hc p q).comp continuous_snd).mul (continuous_duo h k))
  rw [integral_prod _ (he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    bands,bands,(h.mark₂ (k.evaluate (tap p q))).read i j]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [d2_swap,(k.mark₂ (h.evaluate (sample x))).read p q,
    ← integral_const_mul]
  simp only [duo,d2_swap (V (sample _))]

end Warm

end Critical.Tangent.Cubic
