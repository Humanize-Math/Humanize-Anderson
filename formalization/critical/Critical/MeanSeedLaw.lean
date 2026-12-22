import Critical.ContactSeedHeight
import FixedMass.PhysicalInitialClampedMeanForm

/-! The clamped noise has exactly zero mean. Transfer this identity
to the resampled tape before estimating the resolvent correction. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Scan
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 240000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {n : ℕ}


theorem mean_linear (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (i : Cutoff) (hB : 0 ≤ B) (c : ℝ) (f g : UnitTorusL2) :
    (∫ z, kernelPair (initialEffectivePotential B i.strength i.ε c
      (Resampling.field φ W i z)) f g ∂(normalProduct P : Measure (Ω × ℝ))) =
      ((-c:ℝ):ℂ)*⟪f,g⟫_ℂ := by
  let U := initialEffectivePotential B i.strength i.ε c
  have hc : Continuous U := torusMultiplicationCLM.continuous.comp
    ((clamp_cont i B).sub continuous_const)
  have hm := measurable_kernelPair (A := U) (fun u =>
    hc.measurable.apply_continuousLinearMap u) f g
  have he : IdentDistrib (Resampling.field φ W i) (φ.sample W i.ε)
      (normalProduct P : Measure (Ω × ℝ)) (P : Measure Ω) :=
    ⟨(Resampling.field_measurable φ W i).aemeasurable,(φ.measurable_sample W _).aemeasurable,
      Resampling.field_law φ W i⟩
  refine (he.comp hm).integral_eq.trans ?_
  have hh := integral_clampedScreeningInitial_kernelPair φ W hB i.positive i.strength c f g
  simp only [clampedScreeningInitial_operator_eq] at hh
  exact hh

theorem mean_resolvent (h : v.p.Born W φ L B c) {t : ℝ} (ht : 0 < t)
    (u : UnitTorus × UnitTorus) (hD : 0 ≤ D)
    (he : eLpNorm (fun z => physicalHeatSmoothedKernel ht (first v z) u) 1 (supply P) ≤
      ENNReal.ofReal D) :
    ‖∫ z, startEntry ht v u z ∂supply P‖ ≤
      |c-1| * (‖physicalHeatVector ht u.1‖ * ‖physicalHeatVector ht u.2‖) + D := by
  let R (z : Space Ω) := physicalHeatSmoothedKernel ht (first v z) u
  have hr : MemLp R 1 (supply P) :=
    ⟨(first_meas h.origin ht u).aestronglyMeasurable,lt_of_le_of_lt he ENNReal.ofReal_lt_top⟩
  have hi := hr.integrable le_rfl
  have hb : ‖∫ z, R z ∂supply P‖ ≤ D := by
    refine (norm_integral_le_integral_norm R).trans ?_
    rw [← ENNReal.ofReal_le_ofReal_iff hD,ofReal_integral_norm_eq_lintegral_enorm hi,
      ← eLpNorm_one_eq_lintegral_enorm]
    exact he
  let f := physicalHeatVector ht u.1
  let g := physicalHeatVector ht u.2
  have hx : Integrable (startEntry ht v u) (supply P) :=
    (start_mem (n := 1) h.origin ht u).integrable (by simp)
  have hl : (∫ z, startEntry ht v u z ∂supply P) - (∫ z, R z ∂supply P) =
      ((-(c-1):ℝ):ℂ)*⟪f,g⟫_ℂ := by
    rw [← integral_sub hx hi]
    refine Eq.trans ?_ (mean_linear (Seed.copy W 0) φ v.p.i h.origin.start.hb.le (c-1) f g)
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [startEntry,R]
    rw [← physicalHeatSmoothedKernel_sub_operator,first,(multiplier h z).2,
      ← sub_eq_add_neg,sub_sub_cancel]
    rfl
  rw [sub_eq_iff_eq_add.mp hl]
  refine (norm_add_le _ _).trans (add_le_add ?_ hb)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_neg]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm f g) (abs_nonneg _)

end Critical.Shield.Alarm.OffBall.Source.Boot
