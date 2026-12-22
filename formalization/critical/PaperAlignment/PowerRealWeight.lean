import PaperAlignment.PowerRealAverage
import Critical.AlarmMeanFrame
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
namespace Critical.Tangent.Even
open MeasureTheory ProbabilityTheory PAM4D FixedMass FreeSum.RealOrder Shield.Alarm.Mass Set Filter
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance realWeightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance realWeightVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 320000
set_option Elab.async false
local notation "Pair" => UnitTorus × UnitTorus
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Ω → UnitTorusOperator} {p L : ℝ}

/-- Weighted integration of a random field against either leg of a kernel
costs precisely the spatial L¹ norm of the probe, at unchanged order. -/
theorem weighted_smoothing (hV : AEStronglyMeasurable V μ)
    (w : UnitTorusL2) {F : UnitTorusOperator × UnitTorus → ℂ}
    (hf : Continuous F) {Y : Ω → ℂ} (hy : AEStronglyMeasurable Y μ) (hl : 0 ≤ L)
    (hb : ∀ t, MomentBound μ p (fun z => F (V z,t)) L)
    (hd : ∀ z, ‖Y z‖ ≤ ∫ t : UnitTorus, ‖w t‖ * ‖F (V z,t)‖) :
    MomentBound μ p Y (volumeCost w * L) := by
  let ρ := (volume : Measure UnitTorus).withDensity (fun t => ENNReal.ofReal ‖w t‖)
  have hi := ((Lp.memLp w).integrable (by norm_num)).norm
  have he : ρ univ = ENNReal.ofReal (volumeCost w) := by
    unfold ρ
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun t => norm_nonneg _))]
    <;> rfl
  letI : IsFiniteMeasure ρ := ⟨by rw [he]; exact ENNReal.ofReal_lt_top⟩
  let G (q : Ω × UnitTorus) := ‖F (V q.1,q.2)‖
  have hm (ν : Measure UnitTorus) (hν : IsProbabilityMeasure ν) :
      AEStronglyMeasurable G (μ.prod ν) := by
    have hh := hV.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (ν:=ν))
    exact hf.norm.comp_aestronglyMeasurable (hh.prodMk measurable_snd.aestronglyMeasurable)
  have h := MomentBound.set_average (p:=p) (F:=G) (ρ:=ρ) hl hm
    (fun t => (hb t).norm) univ
  rw [Measure.real,he,ENNReal.toReal_ofReal (volumeCost_pos w),Measure.restrict_univ] at h
  refine h.major hy (ae_of_all _ fun z => ?_)
  refine (hd z).trans (le_trans ?_ (Real.le_norm_self _))
  unfold ρ
  rw [integral_withDensity_eq_integral_toReal_smul₀ hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul,G,le_refl]

end Critical.Tangent.Even
end
