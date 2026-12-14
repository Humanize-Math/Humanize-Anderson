import FixedMass.CoreStripApproxVariance

/-! Standard-deviation transport and the two strip moment bounds from
the same box integrals used in the coarse MGF. -/

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section
namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem memLp_centeredKernelStatistic {F : Ω → ℝ} (hF : MemLp F 2 μ) :
    MemLp (centeredKernelStatistic μ F) 2 μ := hF.sub (memLp_const _)

private theorem memLp_of_abs_bound {F : Ω → ℝ} (hF : Measurable F) {d : ℝ} (hD : ∀ᵐ p ∂μ, |F p| ≤ d) :
    MemLp F 2 μ := MemLp.of_bound hF.aestronglyMeasurable d
      (by simpa only [Real.norm_eq_abs] using hD)

omit [IsProbabilityMeasure μ] in
private theorem abs_sum_sub_le {I : Type*} [Fintype I] (F G : I → Ω → ℝ) (e : I → ℝ)
    (h : ∀ i, ∀ᵐ p ∂μ, |F i p-G i p| ≤ e i) :
    ∀ᵐ p ∂μ, |(∑ i, F i p)-(∑ i, G i p)| ≤ ∑ i, e i := by
  filter_upwards [ae_all_iff.2 h] with p hp
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hp i)

omit [IsProbabilityMeasure μ] in
private theorem sum_centeredKernelStatistic {I : Type*} [Fintype I] (F : I → Ω → ℝ)
    (hF : ∀ i, Integrable (F i) μ) :
    centeredKernelStatistic μ (fun p ↦ ∑ i, F i p) =
      fun p ↦ ∑ i, centeredKernelStatistic μ (F i) p := by
  funext p
  unfold centeredKernelStatistic
  rw [integral_finset_sum _ (fun i _ ↦ hF i),Finset.sum_sub_distrib]

private theorem integral_centered_eq_zero {F : Ω → ℝ} (hF : Integrable F μ) :
    (∫ p, centeredKernelStatistic μ F p ∂μ) = 0 := by
  unfold centeredKernelStatistic
  rw [integral_sub hF (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,sub_self]

set_option maxHeartbeats 1300000 in
theorem coreStrip_moments_of_localization {I J : Type*} [Fintype I] [Fintype J]
    (X X' : I → Ω → ℝ) (Y Y' : J → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hX' : ∀ i, Measurable (X' i))
    (hY : ∀ j, Measurable (Y j)) (hY' : ∀ j, Measurable (Y' j))
    (MX EX : I → ℝ) (MY EY : J → ℝ)
    (hEX : ∀ i, 0 ≤ EX i) (hEY : ∀ j, 0 ≤ EY j)
    (hBX : ∀ i, ∀ᵐ p ∂μ, |X' i p| ≤ MX i)
    (hBY : ∀ j, ∀ᵐ p ∂μ, |Y' j p| ≤ MY j)
    (hDX : ∀ i, ∀ᵐ p ∂μ, |X i p-X' i p| ≤ EX i)
    (hDY : ∀ j, ∀ᵐ p ∂μ, |Y j p-Y' j p| ≤ EY j) :
    let C₀ := centeredKernelStatistic μ
    let Z (p : Ω) := (∑ i, C₀ (X i) p) + (∑ j, C₀ (Y j) p)
    let T (p : Ω) := ∑ i, C₀ (X' i) p
    let B (p : Ω) := ∑ j, C₀ (Y' j) p
    let B₀ (p : Ω) := ∑ j, Y j p
    let d := 2*((∑ i, EX i)+(∑ j, EY j))
    |Real.sqrt (variance Z μ) - Real.sqrt (variance T μ)| ≤ Real.sqrt (variance B μ)+d ∧
      variance B μ ≤ 2*variance B₀ μ + 8*(∑ j, EY j)^2 ∧
      (∑ j, ∫ p, (C₀ (Y' j) p)^2 ∂μ) ≤ 2*(∑ j, variance (Y j) μ)+8*(∑ j, EY j)^2 := by
  intro C₀ Z T B B₀ d
  let ΔX (i : I) := fun p ↦ X i p-X' i p
  let ΔY (j : J) := fun p ↦ Y j p-Y' j p
  let Δ (p : Ω) := (∑ i, ΔX i p)+(∑ j, ΔY j p)
  let E := C₀ Δ
  have hLX' (i : I) : MemLp (X' i) 2 μ := memLp_of_abs_bound (hX' i) (hBX i)
  have hLY' (j : J) : MemLp (Y' j) 2 μ := memLp_of_abs_bound (hY' j) (hBY j)
  have hLΔX (i : I) : MemLp (ΔX i) 2 μ := memLp_of_abs_bound ((hX i).sub (hX' i)) (hDX i)
  have hLΔY (j : J) : MemLp (ΔY j) 2 μ := memLp_of_abs_bound ((hY j).sub (hY' j)) (hDY j)
  have hLX (i : I) : MemLp (X i) 2 μ := by
    rw [show X i = ΔX i+X' i from funext (fun p ↦ (sub_add_cancel (X i p) (X' i p)).symm)]
    exact (hLΔX i).add (hLX' i)
  have hLY (j : J) : MemLp (Y j) 2 μ := by
    rw [show Y j = ΔY j+Y' j from funext (fun p ↦ (sub_add_cancel (Y j p) (Y' j p)).symm)]
    exact (hLΔY j).add (hLY' j)
  have hLΔ : MemLp Δ 2 μ := (memLp_finset_sum _ (fun i _ ↦ hLΔX i)).add
    (memLp_finset_sum _ (fun j _ ↦ hLΔY j))
  have hLT : MemLp T 2 μ := memLp_finset_sum _ fun i _ ↦ memLp_centeredKernelStatistic (hLX' i)
  have hLB : MemLp B 2 μ := memLp_finset_sum _ fun j _ ↦ memLp_centeredKernelStatistic (hLY' j)
  have hLE : MemLp E 2 μ := memLp_centeredKernelStatistic hLΔ
  have hMΔ : (∫ p, Δ p ∂μ) =
      (∑ i, ((∫ p, X i p ∂μ) - ∫ p, X' i p ∂μ)) +
      (∑ j, ((∫ p, Y j p ∂μ) - ∫ p, Y' j p ∂μ)) := by
    unfold Δ
    rw [integral_add (integrable_finset_sum _ (fun i _ ↦ (hLΔX i).integrable one_le_two))
      (integrable_finset_sum _ (fun j _ ↦ (hLΔY j).integrable one_le_two)),
      integral_finset_sum _ (fun i _ ↦ (hLΔX i).integrable one_le_two),
      integral_finset_sum _ (fun j _ ↦ (hLΔY j).integrable one_le_two)]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ integral_sub ((hLX i).integrable one_le_two) ((hLX' i).integrable one_le_two)
    · exact Finset.sum_congr rfl fun j _ ↦ integral_sub ((hLY j).integrable one_le_two) ((hLY' j).integrable one_le_two)
  have hZ : Z = T+B+E := by
    funext p
    dsimp only [Z,T,B,E,C₀,centeredKernelStatistic,Pi.add_apply]
    rw [hMΔ]
    simp only [Δ,ΔX,ΔY,Finset.sum_sub_distrib]
    abel
  have hΔ : ∀ᵐ p ∂μ, |Δ p| ≤ (∑ i, EX i)+(∑ j, EY j) := by
    filter_upwards [abs_sum_sub_le X X' EX hDX,abs_sum_sub_le Y Y' EY hDY] with p hx hy
    dsimp only [Δ,ΔX,ΔY]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
    exact (abs_add_le _ _).trans (add_le_add hx hy)
  have hE : ∀ᵐ p ∂μ, |E p| ≤ d := by
    have hM : |∫ p, Δ p ∂μ| ≤ (∑ i, EX i)+(∑ j, EY j) := by
      simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using
        norm_integral_le_of_norm_le_const (μ := μ) (f := Δ)
          (hΔ.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h)
    filter_upwards [hΔ] with p hp
    exact (abs_sub _ _).trans ((add_le_add hp hM).trans_eq (by dsimp only [d]; ring))
  have hT₀ : (∫ p, T p ∂μ) = 0 := by
    rw [← sum_centeredKernelStatistic X' (fun i ↦ (hLX' i).integrable one_le_two)]
    exact integral_centered_eq_zero (integrable_finset_sum _ fun i _ ↦ (hLX' i).integrable one_le_two)
  have hB₀ : (∫ p, B p ∂μ) = 0 := by
    rw [← sum_centeredKernelStatistic Y' (fun j ↦ (hLY' j).integrable one_le_two)]
    exact integral_centered_eq_zero (integrable_finset_sum _ fun j _ ↦ (hLY' j).integrable one_le_two)
  have hd : 0 ≤ d := mul_nonneg (by norm_num)
    (add_nonneg (Finset.sum_nonneg fun i _ ↦ hEX i) (Finset.sum_nonneg fun j _ ↦ hEY j))
  have hStd := abs_sqrt_variance_core_sub_le T B E hLT hLB hLE hT₀ hB₀
    (integral_centered_eq_zero (hLΔ.integrable one_le_two)) hd hE
  refine ⟨by rw [hZ]; exact hStd,?_,sum_integral_sq_centeredApprox_le Y Y' hLY hLY' EY hEY hDY⟩
  rw [variance_of_integral_eq_zero hLB.aestronglyMeasurable.aemeasurable hB₀]
  have hB' : B = centeredKernelStatistic μ (fun p ↦ ∑ j, Y' j p) :=
    (sum_centeredKernelStatistic Y' (fun j ↦ (hLY' j).integrable one_le_two)).symm
  rw [hB']
  exact integral_sq_centeredApprox_le (memLp_finset_sum _ fun j _ ↦ hLY j)
    (memLp_finset_sum _ fun j _ ↦ hLY' j) (Finset.sum_nonneg fun j _ ↦ hEY j)
    (abs_sum_sub_le Y Y' EY hDY)

end FixedMass
