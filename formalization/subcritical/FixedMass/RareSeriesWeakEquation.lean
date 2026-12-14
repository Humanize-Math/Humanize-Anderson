import FixedMass.RareKatoApproximation

/-! An absolutely summable sequence of marked potentials in the
finite tests gives the L¹ screening source of the limiting equation. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 550000
set_option maxRecDepth 3000

theorem integrable_rare_series_and_ae_summable_of_integral_norms {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (f : ℕ → X → ℝ) (hf : ∀ i, Integrable (f i) ν)
    (hSum : Summable (fun i => ∫ x,‖f i x‖ ∂ν)) :
    Integrable (fun x => ∑' i, f i x) ν ∧
      ∀ᵐ x ∂ν, Summable (fun i => ‖f i x‖) := by
  have hNormMa (i : ℕ) : AEMeasurable (fun x => ‖f i x‖ₑ) ν := (hf i).aestronglyMeasurable.enorm
  have hInt : (∫⁻ x,∑' i, ‖f i x‖ₑ ∂ν) < ⊤ := by
    rw [lintegral_tsum hNormMa]
    have hF (i : ℕ) : (∫⁻ x,‖f i x‖ₑ ∂ν) = ENNReal.ofReal (∫ x,‖f i x‖ ∂ν) :=
      (ofReal_integral_norm_eq_lintegral_enorm (hf i)).symm
    simp_rw [hF]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hSum]
    exact ENNReal.ofReal_lt_top
  have hAE : ∀ᵐ x ∂ν, Summable (fun i => ‖f i x‖) := by
    refine (ae_lt_top' (AEMeasurable.ennreal_tsum hNormMa) hInt.ne).mono fun x hx => ?_
    change Summable (fun i => (‖f i x‖₊ : ℝ))
    rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
    exact hx.ne
  have hMeas : AEStronglyMeasurable (fun x => ∑' i, f i x) ν := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (Finset.range n).aestronglyMeasurable_sum fun i _ => (hf i).aestronglyMeasurable)
      (hAE.mono fun x hx => hx.of_norm.hasSum.tendsto_sum_nat)
  refine ⟨⟨hMeas,(lintegral_mono_ae ?_).trans_lt hInt⟩,hAE⟩
  filter_upwards [hAE] with x hx
  change ‖∑' i,f i x‖ₑ ≤ ∑' i,‖f i x‖ₑ
  rw [← ofReal_norm_eq_enorm]
  refine (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hx)).trans_eq ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hx]
  simp only [ofReal_norm_eq_enorm]

def rareSummedAddedPotential (B : ℕ → Coordinates 4 → ℝ) (x : Coordinates 4) : ℝ :=
  ∑' i, B i x

theorem integrable_rareSummedAddedPotential_mul
    (B : ℕ → Coordinates 4 → ℝ) (u : EuclideanRealL2)
    (hB : ∀ n, Integrable (fun x => B n x*u x))
    (hSum : Summable (fun n => ∫ x,‖B n x*u x‖)) :
    Integrable (fun x => rareSummedAddedPotential B x*u x) := by
  refine (integrable_rare_series_and_ae_summable_of_integral_norms (fun n x => B n x*u x) hB hSum).1.congr
    (.of_forall fun x => ?_)
  exact tsum_mul_right

theorem rareSummedAddedPotential_test_pairing
    (B : ℕ → Coordinates 4 → ℝ) (u : EuclideanRealL2) (k : RareWeakPDETest)
    (hB : ∀ n, Integrable (fun x => B n x*u x))
    (hSum : Summable (fun n => ∫ x,‖B n x*u x‖)) (μ : ℝ) :
    (∑' i, μ*(∫ x,k.value x*B i x*u x)) = μ*(∫ x,rareSummedAddedPotential B x*u x*k.value x) := by
  let f (i : ℕ) (x : Coordinates 4) := B i x*u x*k.value x
  have hF (i : ℕ) : Integrable (f i) := integrable_mul_rareWeakPDETest k (hB i)
  obtain ⟨C,hC,hK⟩ := exists_rareWeakPDETest_bound k
  have hSize (i : ℕ) : (∫ x,‖f i x‖) ≤ C*(∫ x,‖B i x*u x‖) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hF i).norm ((hB i).norm.const_mul C) (.of_forall fun x => ?_)
    change ‖B i x*u x*k.value x‖ ≤ C*‖B i x*u x‖
    rw [norm_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _)
  have hSummable : Summable (fun i => ∫ x,‖f i x‖) :=
    (hSum.mul_left C).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hSize
  have hA (i : ℕ) : (∫ x,k.value x*B i x*u x) = ∫ x,f i x :=
    integral_congr_ae (.of_forall fun x => by dsimp [f]; ring)
  simp_rw [hA]
  rw [tsum_mul_left,integral_tsum_of_summable_integral_norm hF hSummable]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  simp only [f,rareSummedAddedPotential,tsum_mul_right]

theorem hasWeakNegativeLaplacian4_of_marked_limit_tests
    (u f : EuclideanRealL2) (L : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (h : Coordinates 4 → ℝ) (hh : MemLp h 2 volume)
    (B : ℕ → Coordinates 4 → ℝ) (μ : ℝ)
    (hB : ∀ n, Integrable (fun x => B n x*u x))
    (hSum : Summable (fun n => ∫ x,‖B n x*u x‖))
    (hEq : ∀ k : RareWeakPDETest,
      ⟪k.negativeLaplacianAsLp,u⟫_ℝ + ⟪k.asLp,L u⟫_ℝ - (∫ x,h x*k.value x*u x) +
        (∑' i, μ*(∫ x,k.value x*B i x*u x)) = ⟪k.asLp,f⟫_ℝ) :
    hasWeakNegativeLaplacian4 u (fun x => f x-(L u) x+h x*u x-μ*rareSummedAddedPotential B x*u x) := by
  intro k
  let v := L u
  let Q := rareSummedAddedPotential B
  have hK : MemLp k.value 2 volume := k.smooth.continuous.memLp_of_hasCompactSupport k.compact
  have hD : MemLp k.negativeLaplacian 2 volume := k.continuous_negativeLaplacian.memLp_of_hasCompactSupport
    k.hasCompactSupport_negativeLaplacian
  have hF := (Lp.memLp f).integrable_mul hK
  have hV := (Lp.memLp v).integrable_mul hK
  change Integrable (fun x => f x*k.value x) at hF
  change Integrable (fun x => v x*k.value x) at hV
  have hHu : Integrable (fun x => h x*u x) := hh.integrable_mul (Lp.memLp u)
  have hH := integrable_mul_rareWeakPDETest k hHu
  have hQ := integrable_mul_rareWeakPDETest k (integrable_rareSummedAddedPotential_mul B u hB hSum)
  change Integrable (fun x => Q x*u x*k.value x) at hQ
  have hTest := hEq k
  change ⟪hD.toLp k.negativeLaplacian,u⟫_ℝ + ⟪hK.toLp k.value,v⟫_ℝ -
      (∫ x,h x*k.value x*u x)+(∑' i, μ*(∫ x,k.value x*B i x*u x)) =
    ⟪hK.toLp k.value,f⟫_ℝ at hTest
  rw [← rareL2_test_pairing u hD,← rareL2_test_pairing v hK,← rareL2_test_pairing f hK,
    rareSummedAddedPotential_test_pairing B u k hB hSum μ] at hTest
  have hHuEq : (∫ x,h x*k.value x*u x) = ∫ x,h x*u x*k.value x :=
    integral_congr_ae (.of_forall fun x => by ring)
  rw [hHuEq] at hTest
  have hR : (∫ x,(f x-v x+h x*u x-μ*Q x*u x)*k.value x) =
      (∫ x,f x*k.value x)-(∫ x,v x*k.value x)+(∫ x,h x*u x*k.value x)-μ*(∫ x,Q x*u x*k.value x) := by
    have hPoint (x : Coordinates 4) :
        (f x-v x+h x*u x-μ*Q x*u x)*k.value x =
          (f x*k.value x-v x*k.value x+h x*u x*k.value x)-μ*(Q x*u x*k.value x) := by ring
    simp_rw [hPoint]
    have hFV : Integrable (fun x => f x*k.value x-v x*k.value x) := hF.sub hV
    have hFVH : Integrable (fun x => f x*k.value x-v x*k.value x+h x*u x*k.value x) := hFV.add hH
    rw [integral_sub hFVH (hQ.const_mul μ),integral_add hFV hH,integral_sub hF hV,integral_const_mul]
  change (∫ x,u x*k.negativeLaplacian x) = ∫ x,(f x-v x+h x*u x-μ*Q x*u x)*k.value x
  rw [hR]
  linarith only [hTest]

end FixedMass
