import FixedMass.PhysicalCoarseGaussianBranch
import FixedMass.PhysicalNonlinearPrefix
import FixedMass.PhysicalThirdDefectCutoffRadius
import FixedMass.PhysicalRoughEvent

/-! Exact weight and clock identities for the two physical linear terms. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

theorem microscopicGaussianPairing_singleTensor_mul_weight
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε g A w : ℝ) (f k : Fin 1 → C(UnitTorus, ℝ)) (ω : Ω) :
    microscopicGaussianPairing φ W ε g (diagonalTensorTest (fun _ : Fin 1 ↦ A*w) f k) ω =
      w*microscopicGaussianPairing φ W ε g (diagonalTensorTest (fun _ : Fin 1 ↦ A) f k) ω := by
  rw [microscopicGaussianPairing_diagonalTensor_eq_operator,
    microscopicGaussianPairing_diagonalTensor_eq_operator,Fin.sum_univ_one,Fin.sum_univ_one]
  ac_rfl

theorem ordinaryEffectivePath_prefix_eq_at_radius
    {Ω : Type*} [MeasurableSpace Ω] {N ℓ : ℕ} {m r₀ r : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hr : 0 < r) (U : ScreeningPotentialSection Ω)
    (q : Fin N → ScreeningRadius) (hℓ : ℓ ≤ N) (s : ℝ) (hs : Real.exp s*r₀=r) :
    ordinaryEffectivePath hm r₀ (physicalScreeningOnSchedulePrefix m hm U q hℓ).operator s =
      fun p ↦ effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2))
        ((physicalScreeningOnProduct m hm U (q ∘ Fin.castLE hℓ)).operator (screeningPrefixView hℓ p)) := by
  rw [ordinaryEffectivePath_eq_atRadius hm hr₀ hr _ s hs]
  funext p
  rw [comp_apply,physicalScreeningOnSchedulePrefix_operator]
  rfl

theorem ordinaryEffectivePath_prefix_eq_of_index_time
    {Ω : Type*} [MeasurableSpace Ω] {N j k : ℕ} {m r₀ u v : ℝ}
    (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin N → ScreeningRadius)
    (hj : j ≤ N) (hk : k ≤ N) (hIndex : j=k) (hTime : u=v) :
    ordinaryEffectivePath hm r₀ (physicalScreeningOnSchedulePrefix m hm U q hj).operator u =
      ordinaryEffectivePath hm r₀ (physicalScreeningOnSchedulePrefix m hm U q hk).operator v := by
  subst k
  subst v
  rfl

theorem physicalRoughKernelGood_effective_eq_of_radius_eq_at_point
    {Ω : Type*} [MeasurableSpace Ω] {m α r R : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hr : 0 < r) (hR : 0 < R) (h : r=R) (U : ScreeningPotentialSection Ω) (z : ℝ) (x : UnitTorus) :
    physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos hr)) r z
      (effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) ∘ U.operator) x =
    physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos hR)) R z
      (effectivePotential (cutoffGreen m (R^2) hm (pow_pos hR 2)) ∘ U.operator) x := by
  subst R
  rfl

theorem measureReal_centered_sub_tail_nat_ge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F G : Ω → ℝ} {D z K E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h : μ.real {ω | D*z^2 < |centeredKernelStatistic μ F ω-centeredKernelStatistic μ G ω|} ≤ K*E) :
    μ.real {ω | ((⌈K⌉₊:ℝ)+1)*D*z^2 <
      |centeredKernelStatistic μ F ω-centeredKernelStatistic μ G ω|} ≤ ((⌈K⌉₊:ℝ)+1)*E := by
  have hK' : K ≤ (⌈K⌉₊:ℝ)+1 := (Nat.le_ceil K).trans (le_add_of_nonneg_right zero_le_one)
  have hT : D*z^2 ≤ ((⌈K⌉₊:ℝ)+1)*D*z^2 := by
    have hOne : (1:ℝ) ≤ (⌈K⌉₊:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hOne hD) (sq_nonneg z)
  have hSub : {ω | ((⌈K⌉₊:ℝ)+1)*D*z^2 <
      |centeredKernelStatistic μ F ω-centeredKernelStatistic μ G ω|} ⊆
      {ω | D*z^2 < |centeredKernelStatistic μ F ω-centeredKernelStatistic μ G ω|} :=
    fun _ hω ↦ hT.trans_lt hω
  exact (measureReal_mono hSub).trans (h.trans (mul_le_mul_of_nonneg_right hK' hE))

end FixedMass
