import FixedMass.PhysicalInitialTruncationCells
import FixedMass.PhysicalNonlinearPrefix
import FixedMass.PhysicalScreeningEmptySchedule

/-! The diagonal truncation error has zero mean for any fixed physical
tensor diagonal, on the same full product sample. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance physicalInitialTensorTruncationUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem centered_physicalInitialTensorTruncation_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) (hClear : ε*(2*(φ.radius+3)) < 1)
    (strength L : ℝ) (ψ : C(UnitTorus, ℝ)) {n : ℕ} (q : Fin n → ScreeningRadius) :
    let T (ω : Ω) := ∫ x, ψ x*physicalInitialTruncationError φ W B strength ε ω x
    let μ := physicalScreeningProductLaw P L q
    ∀ p : Ω × (Fin n → UnitTorusCandidate), centeredKernelStatistic μ (T ∘ Prod.fst) p = T p.1 := by
  intro T μ
  obtain ⟨D,hD,hMom⟩ := φ.exists_integral_physicalInitialTruncationError_pow_le hB (c := 1) zero_lt_one
  let X (ω : Ω) (x : UnitTorus) := ψ x*(ε^2*physicalInitialTruncationError φ W B strength ε ω x)
  have hX : Measurable (uncurry X) := (ψ.continuous.measurable.comp measurable_snd).mul
    ((measurable_physicalInitialTruncationError φ W B strength ε).const_mul (ε^2))
  have hXI : Integrable (uncurry X) (P.prod (volume : Measure UnitTorus)) := by
    have h := integrable_prod_abs_pow_of_uniform_moments P (volume : Measure UnitTorus) X hX
      (B := ‖ψ‖*D*(coupling strength ε)^2) (by positivity) (n := 1) ?_
    · have h' : Integrable (fun p : Ω × UnitTorus ↦ ‖X p.1 p.2‖) (P.prod volume) := by
        simpa only [pow_one,Real.norm_eq_abs] using h
      exact (integrable_norm_iff hX.aestronglyMeasurable).mp h'
    · intro x
      obtain ⟨hI,hLe⟩ := hMom W hε hClear (strength := strength) x 1
      have hEq (ω : Ω) : |X ω x| = |ψ x| * |ε^2*physicalInitialTruncationError φ W B strength ε ω x| :=
        abs_mul _ _
      simp only [one_mul,pow_one,Nat.cast_one,mul_one] at hI hLe ⊢
      simp_rw [hEq]
      refine ⟨hI.const_mul _,?_⟩
      rw [integral_const_mul]
      exact (mul_le_mul (by simpa only [← Real.norm_eq_abs] using ψ.norm_coe_le_norm x) hLe
        (integral_nonneg (fun _ ↦ abs_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
  have hMeanX (x : UnitTorus) : (∫ ω,X ω x ∂P) = 0 := by
    dsimp only [X]
    rw [integral_const_mul,integral_const_mul,integral_physicalInitialTruncationError_zero φ W hB.le strength hε x,
      mul_zero,mul_zero]
  have hScale (ω : Ω) : (∫ x,X ω x) = ε^2*T ω := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [X,T]; ring)
  have hMean : (∫ ω,T ω ∂P) = 0 := by
    have hh := integral_integral_swap hXI
    simp_rw [hScale,hMeanX,integral_const_mul,integral_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (sq_pos_of_pos hε).ne'
  have hInt : Integrable T P := by
    have hh := hXI.integral_prod_left
    change Integrable (fun ω ↦ ∫ x,X ω x) P at hh
    simp_rw [hScale] at hh
    exact (hh.const_mul (ε^2)⁻¹).congr (.of_forall fun ω ↦ by
      change (ε^2)⁻¹*(ε^2*T ω) = T ω
      rw [← mul_assoc,inv_mul_cancel₀ (sq_pos_of_pos hε).ne',one_mul])
  have hF := measurePreserving_physicalScreeningProductLaw_fst P L q
  have hMes : AEStronglyMeasurable T (Measure.map Prod.fst μ) := by
    rw [hF.map_eq]
    exact hInt.aestronglyMeasurable
  have hMap := integral_map hF.measurable.aemeasurable hMes
  rw [hF.map_eq,hMean] at hMap
  intro p
  change T p.1-(∫ ω : Ω × (Fin n → UnitTorusCandidate), T ω.1 ∂μ) = T p.1
  rw [← hMap,sub_zero]

end FixedMass
