import FixedMass.RareMarkedActualAddition
import FixedMass.RareNegligibleCorrection
import FixedMass.RareRayleighTestedLinear
import FixedMass.RareCenteredPotentialStrong

/-! The free-source term in the marked response of the tested rare weak
equation. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance rareMarkedFreeRemainderUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem rareCenteredComplexRestriction_realTransport (L : ℝ) [Fact (0 < L)]
    (A : UnitTorusOperator)
    (hA : ∀ f, unitTorusL2Conjugation (A f) = A (unitTorusL2Conjugation f))
    (u : EuclideanRealL2) :
    rareCenteredComplexRestriction L (rareCenteredRealize (rareTransportOperator L A) u) =
      rareTransportOperator L A (rareCenteredComplexRestriction L u) := by
  let E := (centeredTorusL2Embedding L).toContinuousLinearMap
  let T := rareTransportOperator L A
  have hE : E.adjoint ∘L E = 1 := E.norm_map_iff_adjoint_comp_self.mp
    (centeredTorusL2Embedding L).norm_map
  rw [rareCenteredComplexRestriction,rareCenteredComplexRestriction,
    rareCenteredTorusRestriction_eq_adjoint L,rareCenteredTorusRestriction_eq_adjoint L]
  change rareTorusComplexify L (E.adjoint (E (rareRealOperator T (E.adjoint u)))) =
    T (rareTorusComplexify L (E.adjoint u))
  rw [← ContinuousLinearMap.comp_apply E.adjoint E,hE,ContinuousLinearMap.one_apply]
  exact rareTransportOperator_real_apply L A hA (E.adjoint u)

set_option maxHeartbeats 2600000 in
/-- In physical coordinates the adjoint response paired against the smoothed
test is the rescaled doubly smoothed effective potential paired with the
cutoff Green image of the test. -/
theorem rareCenteredMarked_free_test_identity (L : ℝ) [Fact (0 < L)]
    {m α τ : ℝ} (hm : 0 < m) (hα : 0 < α) (hτ : 0 < τ)
    (U : UnitTorusOperator) (k φ : EuclideanRealL2) :
    let c := L^2
    let K := cutoffGreen m τ hm hτ
    let S := terminalSmoothing α τ hα.le hτ
    let V := effectivePotential K U
    let W := (1+K*V)*S
    let Sₗ := rareCenteredRealize (rareTransportOperator L S)
    let Gₗ := rareCenteredRealize ((c:ℂ) • rareTransportOperator L K)
    let Aₗ := rareCenteredRealize (rareScaledSmoothedPotential L m α τ hm hα.le hτ U)
    ⟪Sₗ φ,rareCenteredRealize (rareTransportOperator L W) k-Sₗ k⟫_ℝ = ⟪Gₗ φ,Aₗ k⟫_ℝ := by
  intro c K S V W Sₗ Gₗ Aₗ
  let J := rareTorusRescaling L
  let r := rareCenteredComplexRestriction L
  let C := rareCenteredRealize (L := L)
  have hc : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (Fact.out : 0 < L)).ne'
  obtain ⟨f,hf⟩ := J.surjective (r φ)
  obtain ⟨g,hg⟩ := J.surjective (r k)
  have hS : r (Sₗ φ) = J (S f) := by
    calc
      _ = rareTransportOperator L S (r φ) :=
        rareCenteredComplexRestriction_realTransport L S (terminalSmoothing_conjugation_commutes hα hτ) φ
      _ = _ := by rw [← hf,rareTransportOperator_apply]
  have hG : r (Gₗ φ) = (c:ℂ) • J (K f) := by
    change r (C ((c:ℂ) • rareTransportOperator L K) φ) = _
    have hG₀ : C ((c:ℂ) • rareTransportOperator L K) = c • C (rareTransportOperator L K) := by
      change C (c • rareTransportOperator L K) = _
      exact map_smul C c _
    rw [hG₀,ContinuousLinearMap.smul_apply]
    have hR (v : EuclideanRealL2) : r (c • v) = (c:ℂ) • r v := by
      dsimp only [r,rareCenteredComplexRestriction]
      simp only [rareCenteredTorusRestriction_eq_adjoint L,map_smul]
      rfl
    rw [hR]
    congr 1
    calc
      _ = rareTransportOperator L K (r φ) :=
        rareCenteredComplexRestriction_realTransport L K (cutoffGreen_conjugation_commutes hm hτ) φ
      _ = _ := by rw [← hf,rareTransportOperator_apply]
  change ⟪Sₗ φ,C (rareTransportOperator L W) k-C (rareTransportOperator L S) k⟫_ℝ =
    ⟪Gₗ φ,C ((c:ℂ)⁻¹ • rareTransportOperator L (S*V*S)) k⟫_ℝ
  rw [inner_sub_right,rareCenteredRealize_inner_eq_restriction,rareCenteredRealize_inner_eq_restriction,
    rareCenteredRealize_inner_eq_restriction]
  change (⟪r (Sₗ φ),rareTransportOperator L W (r k)⟫_ℂ).re -
    (⟪r (Sₗ φ),rareTransportOperator L S (r k)⟫_ℂ).re =
      (⟪r (Gₗ φ),((c:ℂ)⁻¹ • rareTransportOperator L (S*V*S)) (r k)⟫_ℂ).re
  rw [hS,hG,← hg,ContinuousLinearMap.smul_apply]
  simp only [rareTransportOperator_apply,J,inner_smul_left,inner_smul_right,
    LinearIsometryEquiv.inner_map_map,Complex.conj_ofReal,← Complex.ofReal_inv]
  rw [← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mp hc),Complex.ofReal_one,one_mul,
    ← Complex.sub_re,← inner_sub_right,← ContinuousLinearMap.sub_apply]
  have hAlg : W-S = K*V*S := by dsimp only [W]; noncomm_ring
  rw [hAlg]
  exact congrArg Complex.re (rareMarkedCorrection_inner hm hα.le hτ U g f)

/-- The tested heat operator has the same smoothing parameter after physical
transport. -/
theorem rareCenteredRealize_transport_terminalSmoothing (L : ℝ) [Fact (0 < L)]
    {α τ : ℝ} (hα : 0 ≤ α) (hτ : 0 < τ) :
    rareCenteredRealize (rareTransportOperator L (terminalSmoothing α τ hα hτ)) =
      rareCenteredSmoothing L (α*(L^2*τ)) (mul_nonneg hα (mul_nonneg (sq_nonneg L) hτ.le)) := by
  have hTransport : rareTransportOperator L (terminalSmoothing α τ hα hτ) =
      torusFourierHeat (L := L) (α*(L^2*τ)) (mul_nonneg hα (mul_nonneg (sq_nonneg L) hτ.le)) := by
    ext g : 1
    obtain ⟨f,rfl⟩ := (rareTorusRescaling L).surjective g
    rw [rareTransportOperator_apply,terminalSmoothing_eq_torusFourierHeat]
    have h := rareTorusHeat_rescale L (mul_nonneg hα hτ.le) f
    simpa only [mul_left_comm] using h.symm
  rw [hTransport]
  change centeredTorusOperator (rareRealOperator _) = _
  rw [rareRealOperator_torusFourierHeat]
  rfl

end
end FixedMass
