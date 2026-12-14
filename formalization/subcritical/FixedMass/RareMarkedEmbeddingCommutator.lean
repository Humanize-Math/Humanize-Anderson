import FixedMass.RareMarkedEmbeddingCutoff
import FixedMass.RareMarkedRealTransport

/-! Equality of the physical and centered cutoff commutator norms. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem rareTorusComplexify_mul_of_real (L : ℝ) [Fact (0 < L)]
    (F : C(PAMTorus L,ℂ)) (hF : ∀ x, F x = ((F x).re : ℂ)) (u : TorusRealL2 L) :
    rareTorusComplexify L (rareRealOperator (torusMultiplication F) u) =
      torusMultiplication F (rareTorusComplexify L u) := by
  let C := rareTorusComplexify L
  let R := rareRealOperator (torusMultiplication F)
  let M := torusMultiplication F
  have hL : ⇑(C (R u)) =ᵐ[(volume : Measure (PAMTorus L))] fun x => (R u x : ℂ) :=
    Complex.ofRealCLM.coeFn_compLpL _
  have hR : ⇑(R u) =ᵐ[(volume : Measure (PAMTorus L))] fun x => (M (C u) x).re :=
    Complex.reCLM.coeFn_compLpL _
  have hC : ⇑(C u) =ᵐ[(volume : Measure (PAMTorus L))] fun x => (u x : ℂ) :=
    Complex.ofRealCLM.coeFn_compLpL _
  apply Lp.ext
  filter_upwards [hL,hR,torusMultiplication_coe F (C u),hC] with x hl hr hm hc
  change C (R u) x = M (C u) x
  change M (C u) x = F x*C u x at hm
  rw [hl,hr,hm,hc,hF x,← Complex.ofReal_mul,Complex.ofReal_re]

theorem rareCenteredRealize_cutoff_commutator_norm (L : ℝ) [Fact (0 < L)]
    (A : UnitTorusOperator)
    (hA : ∀ u, unitTorusL2Conjugation (A u) = A (unitTorusL2Conjugation u))
    {χ : Coordinates 4 → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ rareCenteredOpenCell L)
    (h₀ : ∀ z, 0 ≤ χ z) (h₁ : ∀ z, χ z ≤ 1) (u : EuclideanRealL2) :
    let M := rareEuclideanCutoffMultiplication χ hχ.measurable h₀ h₁
    let W := rareCenteredRealize (rareTransportOperator L A)
    let R := rareCenteredComplexRestriction L
    let F := rareCenteredRealCutoff L hχ hχc hχs
    let M' := torusMultiplication F
    let W' := rareTransportOperator L A
    ‖M (W u)-W (M u)‖ = ‖M' (W' (R u))-W' (M' (R u))‖ := by
  intro M W R F M' W'
  let P := centeredTorusL2Embedding L
  let T := P.toContinuousLinearMap.adjoint
  let C := rareTorusComplexify L
  let S := rareRealOperator W'
  let Q := rareRealOperator M'
  have hF (x : PAMTorus L) : F x = ((F x).re : ℂ) := by
    change (χ (rareCenteredRepresentative L x) : ℂ) =
      (((χ (rareCenteredRepresentative L x) : ℂ)).re : ℂ)
    rw [Complex.ofReal_re]
  have hPT (v : EuclideanRealL2) : C (T v) = R v := by
    change rareTorusComplexify L ((centeredTorusL2Embedding L).toContinuousLinearMap.adjoint v) =
      rareTorusComplexify L (rareCenteredTorusRestriction L v)
    rw [rareCenteredTorusRestriction_eq_adjoint]
  have hMP (v : TorusRealL2 L) : M (P v) = P (Q v) :=
    (centeredTorusL2Embedding_cutoff L hχ hχc hχs h₀ h₁ v).symm
  have hRM : R (M u) = M' (R u) :=
    rareCenteredComplexRestriction_cutoff L hχ hχc hχs h₀ h₁ u
  have hCQ (v : TorusRealL2 L) : C (Q v) = M' (C v) :=
    rareTorusComplexify_mul_of_real L F hF v
  have hCS (v : TorusRealL2 L) : C (S v) = W' (C v) :=
    rareTransportOperator_real_apply L A hA v
  change ‖M (P (S (T u)))-P (S (T (M u)))‖ = _
  rw [hMP,← map_sub,P.norm_map,← rareTorusComplexify_norm, map_sub]
  change ‖C (Q (S (T u)))-C (S (T (M u)))‖ = _
  rw [hCQ,hCS,hCS,hPT,hPT,hRM]

end FixedMass
