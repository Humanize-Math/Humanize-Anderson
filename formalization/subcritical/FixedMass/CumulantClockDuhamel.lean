import FixedMass.CumulantNormTimeIntegral

/-! Weighted integration of a spatial cumulant evolution at fixed
observation heat, with the time derivatives given on the closed interval. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical Interval

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem scaledCumulantNorm_clockDuhamel {n : ℕ} {a b R : ℝ}
    (hR : 0 < R) (hab : a ≤ b) (p : ℤ)
    (F G : ℝ → (Fin n → PAMTorus 1) → ℂ) (hFa : Integrable (F a))
    (hG : Measurable (fun z : Icc a b × (Fin n → PAMTorus 1) => G z.1.1 z.2))
    (hBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Icc a b × (Fin n → PAMTorus 1), ‖G z.1.1 z.2‖ ≤ C)
    (hDeriv : ∀ s ∈ Icc a b, ∀ z, HasDerivAt (fun u => F u z) (G s z) s) :
    (∀ z, F b z = F a z+∫ s in Ioc a b,G s z) ∧
      IntegrableOn (fun s => scaledCumulantNorm p R (G s)) (Ioc a b) ∧
      scaledCumulantNorm p R (F b) ≤ scaledCumulantNorm p R (F a)+
        ∫ s in Ioc a b,scaledCumulantNorm p R (G s) := by
  let Z := Fin n → PAMTorus 1
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let ρ (s : ℝ) : Icc a b := ⟨max a (min b s),le_max_left _ _,max_le hab (min_le_left _ _)⟩
  let Y (s : ℝ) (z : Z) := G (ρ s).1 z
  have hρ : Measurable ρ :=
    ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _).measurable
  have hρEq (s : ℝ) (hs : s ∈ Ioc a b) : (ρ s).1 = s := by
    change max a (min b s) = s
    rw [min_eq_right hs.2,max_eq_right hs.1.le]
  obtain ⟨C,hC,hCb⟩ := hBound
  have hY : Measurable (uncurry Y) := by
    change Measurable ((fun z : Icc a b × Z => G z.1.1 z.2) ∘ fun z : ℝ × Z => (ρ z.1,z.2))
    exact hG.comp ((hρ.comp measurable_fst).prodMk measurable_snd)
  have hYB (s : ℝ) (z : Z) : ‖Y s z‖ ≤ C := hCb (ρ s,z)
  have hYI : Integrable (uncurry Y) (μ.prod volume) :=
    (integrable_const C).mono' hY.aestronglyMeasurable (.of_forall fun z => hYB z.1 z.2)
  have hPoint (z : Z) : Integrable (fun s => Y s z) μ :=
    (integrable_const C).mono' (hY.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun s => hYB s z)
  have hEqG (z : Z) : F b z = F a z+(∫ s in Ioc a b,G s z) := by
    have hae : (fun s => Y s z) =ᵐ[μ] fun s => G s z := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
      exact congrArg (fun u => G u z) (hρEq s hs)
    have hInt : IntervalIntegrable (fun s => G s z) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ((hPoint z).congr hae)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hDeriv s (by simpa only [uIcc_of_le hab] using hs) z) hInt
    rw [intervalIntegral.integral_of_le hab] at h
    linear_combination -h
  have hNormEq : (fun s => scaledCumulantNorm p R (Y s)) =ᵐ[μ] fun s => scaledCumulantNorm p R (G s) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
    exact congrArg (fun u => scaledCumulantNorm p R (G u)) (hρEq s hs)
  refine ⟨hEqG,(integrable_scaledCumulantNorm_param μ hR p Y hYI).congr hNormEq,?_⟩
  have hEq (z : Z) : F b z = F a z+∫ s,Y s z ∂μ := by
    rw [hEqG z]
    apply congrArg (F a z+·)
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs =>
      (congrArg (fun u => G u z) (hρEq s hs)).symm
  have h := scaledCumulantNorm_add_integral_le μ hR p (F a) (F b) Y hFa hYI hEq
  exact h.trans_eq (congrArg (scaledCumulantNorm p R (F a)+·) (integral_congr_ae hNormEq))

end FixedMass
