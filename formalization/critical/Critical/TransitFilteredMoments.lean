import Critical.TransitFiltered
import Critical.TransitSparseMeanPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredMomentsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


namespace Sparse
open Tangent.Even
open scoped ENNReal
local notation "μ" => (volume : Measure UnitTorus)
local instance filteredProbability : IsProbabilityMeasure (μ) := ⟨by rw [torusVolume4]; norm_num⟩
variable {E : Set Ω} {τ : ℝ} {T : Ω → UnitTorusOperator}
local notation "ν" => (Measure.restrict (P : Measure Ω) E)

private theorem rootLp {H : Type*} [NormedAddCommGroup H] {Y : Ω → H} {n : ℕ} (hb : 0 ≤ B)
    :
    eLpNorm (fun z => ‖Y z‖^2) n ν ≤ ENNReal.ofReal (B^2) ↔
      eLpNorm Y ((2*n : ℕ):ℝ≥0∞) ν ≤ ENNReal.ofReal B := by
  have h := eLpNorm_norm_rpow («μ» := ν) (p := (n:ℝ≥0∞)) Y (show 0 < ((2:ℕ):ℝ) by norm_num)
  have he : eLpNorm (fun z => ‖Y z‖^2) n ν =
      eLpNorm Y ((2*n : ℕ):ℝ≥0∞) ν ^ 2 := by
    simpa only [Real.rpow_natCast,ENNReal.rpow_natCast,
      Nat.cast_mul,ENNReal.ofReal_natCast,mul_comm (n:ℝ≥0∞)] using h
  rw [he,ENNReal.ofReal_pow hb,← ENNReal.rpow_natCast,← ENNReal.rpow_natCast]
  exact ENNReal.rpow_le_rpow_iff (by norm_num)

private theorem projected_average
    (F : Ω → UnitTorus → UnitTorus → ℝ)
    (hm : Measurable (fun z : Ω × UnitTorus × UnitTorus => F z.1 z.2.1 z.2.2))
    (hf : ∀ z x y, 0 ≤ F z x y)
    (hb : ∀ z, ∃ d : ℝ, ∀ x y, F z x y ≤ d)
    (hB : 0 ≤ B)
    (hc : ∀ x y, eLpNorm (fun z => F z x y) (16:ℕ) ν ≤ ENNReal.ofReal B) :
    eLpNorm (fun z => ∫ x, ∫ y, F z x y ∂μ ∂μ) (16:ℕ) ν ≤ ENNReal.ofReal B := by
  let G z x := ∫ y, F z x y ∂μ
  have ha : Measurable (fun z : (Ω × UnitTorus) × UnitTorus => F z.1.1 z.1.2 z.2) :=
    hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hg : Measurable (Function.uncurry G) := ha.stronglyMeasurable.integral_prod_right'.measurable
  have hn : ∀ z x, 0 ≤ G z x := fun z x => integral_nonneg (hf z x)
  have he : ∀ z, ∃ d : ℝ, ∀ x, G z x ≤ d := by
    intro z
    obtain ⟨d,hd⟩ := hb z
    refine ⟨d,fun x => ?_⟩
    refine (integral_mono_of_nonneg (.of_forall (hf z x)) (integrable_const d)
      (.of_forall (hd x))).trans_eq (by simp)
  have hl (x) : eLpNorm (fun z => G z x) (16:ℕ) ν ≤ ENNReal.ofReal B := by
    have hu := Shield.Density.integrate_restricted (P:=P) (E:=E) (μ)
      (fun z y => F z x y) (hm.comp (measurable_fst.prodMk
        (measurable_const.prodMk measurable_snd))) (fun z => hf z x)
      hB (fun z => by obtain ⟨d,hd⟩ := hb z; exact ⟨d,hd x⟩)
      (by decide : 0 < (16:ℕ)) (hc x)
    simpa only [measureReal_univ_eq_one,one_mul] using hu
  simpa only [measureReal_univ_eq_one,one_mul] using
    (Shield.Density.integrate_restricted (P:=P) (E:=E) (μ) G hg hn hB he
      (by decide : 0 < (16:ℕ)) hl)

/-- Uniform moments of the two heat variables control the Hilbert–Schmidt
norm, on the very same restricted sample event. -/
theorem filtered_energy (ht : 0 < τ)
    (hm : AEStronglyMeasurable T ν) (hB : 0 ≤ B)
    (hc : ∀ x, eLpNorm (fun z => physicalHeatSmoothedKernel ht (T z) x)
        ((2*16:ℕ):ℝ≥0∞) ν ≤ ENNReal.ofReal B) :
    Bound ν 32 (fun z => Real.sqrt (energy ht (T z))) B := by
  let V := hm.mk T
  have he : T =ᵐ[ν] V := hm.ae_eq_mk
  suffices hh : Bound ν 32 (fun z => Real.sqrt (energy ht (V z))) B by
    have h : (fun z => Real.sqrt (energy ht (T z))) =ᵐ[ν]
        fun z => Real.sqrt (energy ht (V z)) := he.mono (fun _ hz => congrArg (fun U => Real.sqrt (energy ht U)) hz)
    exact ⟨hB,hh.measured.congr h.symm,(eLpNorm_congr_ae h).trans_le hh.upper⟩
  let F z x y := ‖physicalHeatSmoothedKernel ht (V z) (x,y)‖^2
  have ha : Measurable (fun z : Ω × UnitTorus × UnitTorus => F z.1 z.2.1 z.2.2) := by
    have hv : StronglyMeasurable V := hm.stronglyMeasurable_mk
    have hφ := continuous_physicalHeatVector (L:=1) ht
    have hd : Continuous (fun p : UnitTorusOperator × UnitTorus × UnitTorus =>
        ‖physicalHeatSmoothedKernel ht p.1 p.2‖^2) := by
      unfold physicalHeatSmoothedKernel
      fun_prop
    exact (hd.comp_stronglyMeasurable ((hv.comp_measurable measurable_fst).prodMk
      measurable_snd.stronglyMeasurable)).measurable
  have hg : Measurable (fun z => energy ht (V z)) :=
    ha.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨hB,hg.sqrt.aestronglyMeasurable,?_⟩
  let Y z := Real.sqrt (energy ht (V z))
  apply (rootLp (P:=P) (E:=E) (Y:=Y) (n:=16) hB).mp
  have hh : (fun z => ‖Y z‖^2) = fun z => ∫ x, ∫ y, F z x y ∂μ ∂μ := by
    funext z
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (show 0 ≤ energy ht (V z) from
      integral_nonneg (fun _ => sq_nonneg _))]
    exact integral_prod _ (((continuous_physicalHeatSmoothedKernel ht (V z)).norm.pow
      (2:ℕ)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hh]
  refine projected_average F ha (fun _ _ _ => sq_nonneg _) ?_ (sq_nonneg _) (fun x y => ?_)
  · intro z
    obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image
      ((continuous_physicalHeatSmoothedKernel ht (V z)).norm.pow (2:ℕ)).continuousOn
    exact ⟨C,fun x y => hC ⟨(x,y),mem_univ _,rfl⟩⟩
  · apply (rootLp (P:=P) (E:=E)
      (Y:=fun z => physicalHeatSmoothedKernel ht (V z) (x,y)) (n:=16) hB).mpr
    exact (eLpNorm_congr_ae (he.symm.mono (fun _ hz => congrArg (fun U => physicalHeatSmoothedKernel ht U (x,y)) hz))).trans_le (hc (x,y))

end Sparse

end Gauge.Shot
end Critical.Shield.Method.Vary
