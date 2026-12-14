import FixedMass.PhysicalKernelSmoothing
import FixedMass.TorusSpatialReflection

/-! Weighted scale transport and conservation of the anchored mass for
the literal smoothed stochastic kernels of v9, §4.1. -/

open Filter Function MeasureTheory PAM4D
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsFiniteMeasure P]

omit [IsFiniteMeasure P] in
private theorem physicalRelativeCumulant_time_eq {s t : ℝ} {hs : 0 < s} {ht : 0 < t} {n : ℕ}
    (h : s = t) (V : I → Ω → UnitTorusOperator) (e : (I × Bool) ≃ Fin (n + 1)) :
    physicalRelativeCumulant P hs V e = physicalRelativeCumulant P ht V e := by
  subst t
  rfl

theorem physicalRelativeCumulant_integral_resmooth {s t M : ℝ} {n : ℕ}
    (hs : 0 < s) (ht : 0 < t) (hM : 0 ≤ M)
    (V : I → Ω → UnitTorusOperator) (hV : ∀ i f, Measurable (fun ω ↦ V i ω f))
    (hBound : ∀ i ω, ‖V i ω‖ ≤ M) (e : (I × Bool) ≃ Fin (n + 1))
    (hStationary : ∀ a x, physicalHeatCumulant P ht V ((a + ·) ∘ x) = physicalHeatCumulant P ht V x) :
    (∫ x, physicalRelativeCumulant P (add_pos hs ht) V e x) = ∫ x, physicalRelativeCumulant P ht V e x := by
  obtain ⟨hm,B,hB⟩ := physicalRelativeCumulant_measurable_bounded P ht hM V e hV hBound
  rw [show physicalRelativeCumulant P (add_pos hs ht) V e =
      compactRelativeSmoothing4 1 s (physicalRelativeCumulant P ht V e) from
      funext (physicalRelativeCumulant_resmooth P hs ht hM V hV hBound e hStationary)]
  exact compactRelativeSmoothing4_integral 1 hs _ hm hB

theorem physicalRelativeCumulant_scaleTransport_uniform {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω' I' : Type*} [MeasurableSpace Ω'] [Fintype I'] (μ : Measure Ω')
      [IsFiniteMeasure μ] {r R M : ℝ} (hr : 0 < r) (hrR : r < R), 0 ≤ M →
      ∀ (V : I' → Ω' → UnitTorusOperator), (∀ i f, Measurable (fun ω ↦ V i ω f)) →
      (∀ i ω, ‖V i ω‖ ≤ M) → ∀ (e : (I' × Bool) ≃ Fin (n + 1)) (p : ℤ),
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let hT := mul_pos hα (sq_pos_of_pos (hr.trans hrR))
      (∀ a x, physicalHeatCumulant μ ht V ((a + ·) ∘ x) = physicalHeatCumulant μ ht V x) →
      scaledCumulantNorm p R (physicalRelativeCumulant μ hT V e) ≤
        C * (R / r) ^ p * scaledCumulantNorm p r (physicalRelativeCumulant μ ht V e) := by
  obtain ⟨C,hC,hTransport⟩ := scaledCumulantNorm_heatTransport (n := n) (L := 1) hα
  refine ⟨C,hC,?_⟩
  intro Ω' I' _ _ μ _ r R M hr hrR hM V hV hBound e p ht hT hStat
  let d := α * (R ^ 2 - r ^ 2)
  have hd : 0 < d := mul_pos hα (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by decide)))
  have hEq : physicalRelativeCumulant μ hT V e = physicalRelativeCumulant μ (add_pos hd ht) V e := by
    apply physicalRelativeCumulant_time_eq μ _ V e
    dsimp only [d]
    ring
  obtain ⟨hm,B,hB⟩ := physicalRelativeCumulant_measurable_bounded μ ht hM V e hV hBound
  rw [hEq, show physicalRelativeCumulant μ (add_pos hd ht) V e =
    compactRelativeSmoothing4 1 d (physicalRelativeCumulant μ ht V e) from
    funext (physicalRelativeCumulant_resmooth μ hd ht hM V hV hBound e hStat)]
  exact hTransport hr hrR p _ hm hB

theorem physicalRelativeCumulant_scaleTransport {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r R M : ℝ} (hr : 0 < r) (hrR : r < R), 0 ≤ M →
      ∀ (V : I → Ω → UnitTorusOperator), (∀ i f, Measurable (fun ω ↦ V i ω f)) →
      (∀ i ω, ‖V i ω‖ ≤ M) → ∀ (e : (I × Bool) ≃ Fin (n + 1)) (p : ℤ),
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let hT := mul_pos hα (sq_pos_of_pos (hr.trans hrR))
      (∀ a x, physicalHeatCumulant P ht V ((a + ·) ∘ x) = physicalHeatCumulant P ht V x) →
      scaledCumulantNorm p R (physicalRelativeCumulant P hT V e) ≤
        C * (R / r) ^ p * scaledCumulantNorm p r (physicalRelativeCumulant P ht V e) := by
  obtain ⟨C,hC,hTransport⟩ := physicalRelativeCumulant_scaleTransport_uniform hα n
  exact ⟨C,hC,hTransport P⟩

theorem compactDiagonalProfile4_unit_even {n : ℕ} (t : ℝ) (x : Fin n → UnitTorus) :
    compactDiagonalProfile4 1 t (-x) = compactDiagonalProfile4 1 t x := by
  let T : UnitTorus ≃ᵐ UnitTorus := MeasurableEquiv.neg _
  have hT : MeasurePreserving T (volume : Measure UnitTorus) volume := measurePreserving_unitTorus_neg
  unfold compactDiagonalProfile4
  rw [← hT.integral_comp' (fun y ↦ compactTorusHeat4 1 t y * ∏ j, compactTorusHeat4 1 t (x j - y))]
  apply integral_congr_ae
  refine Eventually.of_forall fun y ↦ ?_
  change compactTorusHeat4 1 t y * (∏ j, compactTorusHeat4 1 t (-x j - y)) =
    compactTorusHeat4 1 t (-y) * (∏ j, compactTorusHeat4 1 t (x j - -y))
  rw [compactTorusHeat4_even]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by rw [show -x j - y = -(x j - -y) by abel, compactTorusHeat4_even]

theorem removeCumulantDiagonal_resmooth {n : ℕ} {s t B : ℝ} (hs : 0 < s) (ht : 0 < t)
    (f : (Fin n → UnitTorus) → ℂ) (hf : Measurable f) (hB : ∀ x, ‖f x‖ ≤ B) :
    removeCumulantDiagonal (s + t) (compactRelativeSmoothing4 1 s f) =
      compactRelativeSmoothing4 1 s (removeCumulantDiagonal t f) := by
  let Z := Fin n → UnitTorus
  let k (v : Z) := (compactDiagonalProfile4 1 s v : ℂ)
  let g := compactDiagonalProjection4 1 t f
  obtain ⟨A,hA⟩ := compactDiagonalProfile4_bounded (n := n) 1 hs
  obtain ⟨D,hD⟩ := compactDiagonalProfile4_bounded (n := n) 1 ht
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hk : Measurable k := Complex.continuous_ofReal.measurable.comp (compactDiagonalProfile4_measurable 1 s)
  have hg : Measurable g := (Complex.continuous_ofReal.measurable.comp (compactDiagonalProfile4_measurable 1 t)).const_mul _
  have hBound (v : Z) : ‖g v‖ ≤ ‖∫ x, f x‖ * D := by
    unfold g compactDiagonalProjection4
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _)
  funext x
  have hT := congrFun (compactDiagonalProjection4_transport 1 hs ht f hf hB) x
  rw [removeCumulantDiagonal, hT]
  change (∫ y, k (x - y) * f y) - (∫ y, k (x - y) * g y) =
    ∫ y, k (x - y) * (f y - g y)
  have hMeas : Measurable (fun y : Z ↦ k (x - y)) := hk.comp (measurable_const.sub measurable_id)
  have hI : Integrable (fun y ↦ k (x - y) * f y) := (integrable_const (A * B)).mono'
    (hMeas.mul hf).aestronglyMeasurable (Eventually.of_forall fun y ↦ by
      rw [norm_mul]
      exact mul_le_mul (hA _) (hB _) (norm_nonneg _) hA₀)
  have hJ : Integrable (fun y ↦ k (x - y) * g y) := (integrable_const (A * (‖∫ x, f x‖ * D))).mono'
    (hMeas.mul hg).aestronglyMeasurable (Eventually.of_forall fun y ↦ by
      rw [norm_mul]
      exact mul_le_mul (hA _) (hBound _) (norm_nonneg _) hA₀)
  simp_rw [mul_sub]
  rw [integral_sub hI hJ]

set_option maxHeartbeats 1300000 in
theorem physicalRelativeCumulant_projected_scaleTransport_uniform {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω)
      [IsFiniteMeasure P] {r R M : ℝ} (hr : 0 < r) (hrR : r < R), 0 ≤ M →
      ∀ (V : I → Ω → UnitTorusOperator), (∀ i f, Measurable (fun ω ↦ V i ω f)) →
      (∀ i ω, ‖V i ω‖ ≤ M) → ∀ (e : (I × Bool) ≃ Fin (n + 1)) (p : ℤ),
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let hT := mul_pos hα (sq_pos_of_pos (hr.trans hrR))
      (∀ a x, physicalHeatCumulant P ht V ((a + ·) ∘ x) = physicalHeatCumulant P ht V x) →
      (∀ x, physicalRelativeCumulant P ht V e (-x) = physicalRelativeCumulant P ht V e x) →
      scaledCumulantNorm p R (removeCumulantDiagonal (α * R ^ 2) (physicalRelativeCumulant P hT V e)) ≤
        (C * (r / R) ^ 2) * (R / r) ^ p *
          scaledCumulantNorm p r (removeCumulantDiagonal (α * r ^ 2) (physicalRelativeCumulant P ht V e)) := by
  obtain ⟨C,hC,hTransport⟩ := scaledCumulantNorm_even_heatTransport (n := n) (L := 1) hα
  refine ⟨C,hC,?_⟩
  intro Ω I _ _ P _ r R M hr hrR hM V hV hBound e p ht hT hStat hEven
  let d := α * (R ^ 2 - r ^ 2)
  have hd : 0 < d := mul_pos hα (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by decide)))
  have hTime : α * R ^ 2 = d + α * r ^ 2 := by dsimp only [d]; ring
  have hEq : physicalRelativeCumulant P hT V e = physicalRelativeCumulant P (add_pos hd ht) V e :=
    physicalRelativeCumulant_time_eq P hTime V e
  let f := physicalRelativeCumulant P ht V e
  obtain ⟨hf,B,hB⟩ := physicalRelativeCumulant_measurable_bounded P ht hM V e hV hBound
  have hResmooth : physicalRelativeCumulant P (add_pos hd ht) V e = compactRelativeSmoothing4 1 d f :=
    funext (physicalRelativeCumulant_resmooth P hd ht hM V hV hBound e hStat)
  have hfi : Integrable f := (integrable_const B).mono' hf.aestronglyMeasurable
    (Eventually.of_forall hB)
  have hGi : Integrable (compactDiagonalProjection4 1 (α * r ^ 2) f) :=
    (compactDiagonalProfile4_integrable_mass (n := n) 1 ht).1.ofReal.const_mul (∫ x, f x)
  let g := removeCumulantDiagonal (α * r ^ 2) f
  have hgm : Measurable g := hf.sub ((Complex.continuous_ofReal.measurable.comp
    (compactDiagonalProfile4_measurable 1 (α * r ^ 2))).const_mul (∫ x, f x))
  have hgEven (x : Fin n → UnitTorus) : g (-x) = g x := by
    simp only [g, removeCumulantDiagonal, compactDiagonalProjection4, f, hEven, compactDiagonalProfile4_unit_even]
  have hMain := hTransport hr hrR p g (hfi.sub hGi) hgm hgEven (removeCumulantDiagonal_mass_zero ht hfi)
  rw [hEq, hResmooth, hTime, removeCumulantDiagonal_resmooth hd ht f hf hB]
  exact hMain

theorem physicalRelativeCumulant_projected_scaleTransport {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r R M : ℝ} (hr : 0 < r) (hrR : r < R), 0 ≤ M →
      ∀ (V : I → Ω → UnitTorusOperator), (∀ i f, Measurable (fun ω ↦ V i ω f)) →
      (∀ i ω, ‖V i ω‖ ≤ M) → ∀ (e : (I × Bool) ≃ Fin (n + 1)) (p : ℤ),
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let hT := mul_pos hα (sq_pos_of_pos (hr.trans hrR))
      (∀ a x, physicalHeatCumulant P ht V ((a + ·) ∘ x) = physicalHeatCumulant P ht V x) →
      (∀ x, physicalRelativeCumulant P ht V e (-x) = physicalRelativeCumulant P ht V e x) →
      scaledCumulantNorm p R (removeCumulantDiagonal (α * R ^ 2) (physicalRelativeCumulant P hT V e)) ≤
        (C * (r / R) ^ 2) * (R / r) ^ p *
          scaledCumulantNorm p r (removeCumulantDiagonal (α * r ^ 2) (physicalRelativeCumulant P ht V e)) := by
  obtain ⟨C,hC,h⟩ := physicalRelativeCumulant_projected_scaleTransport_uniform hα n
  exact ⟨C,hC,h P⟩

end FixedMass
