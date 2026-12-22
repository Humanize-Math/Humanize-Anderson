import Critical.AlarmEndWindow
import FixedMass.PhysicalKernelSmoothing

/-! Full endpoint heat transport on the unit torus contracts the
ordinary L¹ norm. The contraction constant one is independent of
the number of times the variance path visits a new radius. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance scaleHeatFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance scaleHeatProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 670000

variable {l : ℕ} {s : ℝ} {F G : (Fin l → UnitTorus) → ℂ}
local notation "E" => Fin l → UnitTorus

def transport (s : ℝ) (F : (Fin l → UnitTorus) → ℂ) (z : (Fin l → UnitTorus) × (Fin l → UnitTorus)) :=
  (∏ i, torusHeatKernel 1 s (z.1 i,z.2 i)) * F z.2

theorem transport_cont (hs : 0 < s) (h : Continuous F) : Continuous (transport s F) := by
  refine Continuous.mul (continuous_finset_prod _ fun i _ => ?_) (h.comp continuous_snd)
  exact (physicalHeatKernelContinuous s hs).continuous.comp
    (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))

theorem transport_mass (hs : 0 < s) (F : (Fin l → UnitTorus) → ℂ) (y : E) :
    (∫ x, ‖transport s F (x,y)‖) = ‖F y‖ := by
  let f (i : Fin l) (u : UnitTorus) := ‖torusHeatKernel 1 s (u,y i)‖
  have he (i : Fin l) : (∫ u, f i u) = 1 := by
    have hu (u : UnitTorus) : f i u = compactTorusHeat4 1 s (u-y i) := by
      unfold f
      rw [torusHeatKernel,Complex.norm_real,Real.norm_of_nonneg]
      exact periodHeat4Real_nonneg _ _ _
    simp only [hu,integral_sub_right_eq_self,compactTorusHeat4_mass _ hs]
  simp only [transport,norm_mul,norm_prod,integral_mul_const]
  rw [integral_fintype_prod_eq_prod _ f]
  simp only [he,Finset.prod_const_one,one_mul]

theorem contraction (hs : 0 < s) (hf : Continuous F) :
    (∫ z, ‖compactEndpointSmoothing4 1 s F z‖) ≤ ∫ z, ‖F z‖ := by
  letI : BorelSpace (Fin l → UnitTorus) := Pi.borelSpace (X := fun _ => UnitTorus)
  have hi := (transport_cont hs hf).norm.integrable_of_hasCompactSupport
    (μ := (volume : Measure (Fin l → UnitTorus)).prod volume)
    (HasCompactSupport.of_compactSpace _)
  have he : (∫ x, ∫ y, ‖transport s F (x,y)‖) = ∫ y, ‖F y‖ := by
    rw [integral_integral_swap hi]
    simp only [transport_mass hs F]
  rw [← he]
  exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    hi.integral_prod_left (.of_forall fun x => norm_integral_le_integral_norm
      (fun y => transport s F (x,y)))

theorem contraction_sub (hs : 0 < s) (hf : Continuous F) (hg : Continuous G) :
    (∫ z, ‖compactEndpointSmoothing4 1 s F z - compactEndpointSmoothing4 1 s G z‖) ≤
      ∫ z, ‖F z - G z‖ := by
  letI : BorelSpace (Fin l → UnitTorus) := Pi.borelSpace (X := fun _ => UnitTorus)
  have hi {U : (Fin l → UnitTorus) → ℂ} (hu : Continuous U) (x : E) :
      Integrable (fun y => transport s U (x,y)) volume :=
    ((transport_cont hs hu).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine le_trans (le_of_eq ?_) (contraction hs (hf.sub hg))
  apply integral_congr_ae
  filter_upwards with x
  change ‖(∫ y, transport s F (x,y)) - ∫ y, transport s G (x,y)‖ =
    ‖∫ y, transport s (F-G) (x,y)‖
  rw [← integral_sub (hi hf x) (hi hg x)]
  simp only [transport,Pi.sub_apply,mul_sub]

end Critical.Shield.Alarm.Mass.Force
