import FixedMass.RareCenteredTestedLaplacian
import FixedMass.RareMarkedFreeRemainderLimit

/-! The exact finite weak equation in the centered physical coordinates,
using the Euclidean compact smooth test throughout. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance rareCenteredFiniteTestedEquationUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Euclidean source in the unit-torus resolvent equation, with its physical
L² scaling. -/
def rareUnitScaledSource (L : ℝ) [Fact (0 < L)] (f : EuclideanRealL2) : UnitTorusL2 :=
  (L^2) • (rareTorusRescaling L).symm (rareCenteredComplexRestriction L f)

theorem rareCenteredUnitRealification_scaledSource (L : ℝ) [Fact (0 < L)] (f : EuclideanRealL2) :
    (L^2)⁻¹ • rareCenteredUnitRealification L (rareUnitScaledSource L f) =
      centeredTorusL2Embedding L (rareCenteredTorusRestriction L f) := by
  let g := (rareTorusRescaling L).symm (rareCenteredComplexRestriction L f)
  have hG : rareTorusRescaling L g = rareCenteredComplexRestriction L f :=
    (rareTorusRescaling L).apply_symm_apply _
  change (L^2)⁻¹ • rareCenteredUnitRealification L ((L^2) • g) = _
  rw [map_smul,smul_smul,inv_mul_cancel₀ (sq_pos_of_pos (Fact.out : 0 < L)).ne',one_smul]
  exact rareCenteredUnitRealification_eq_embedding_of_rescaling_restriction L g f hG

private theorem rareTorusCorrection_eq_scaled_transport (L : ℝ) [Fact (0 < L)] {m b : ℝ}
    (hm : 0 < m) (hb : 0 < b) :
    rareTorusCorrection L (m/L^2) (L^2*b)
      (div_pos hm (sq_pos_of_pos (Fact.out : 0 < L))) (mul_pos (sq_pos_of_pos (Fact.out : 0 < L)) hb) =
      (((L^2)⁻¹ : ℝ):ℂ) • rareTransportOperator L (freeCorrection m b hm hb) := by
  ext u : 1
  obtain ⟨v,rfl⟩ := (rareTorusRescaling L).surjective u
  rw [ContinuousLinearMap.smul_apply,rareTransportOperator_apply]
  exact rareTorusCorrection_rescale L hm hb v

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
/-- The finite tested equation has the exact double-smoothed potential,
later potential difference, and marked free-source correction in their
common centered real realization. -/
theorem rareCentered_exact_finite_tested_equation (L : ℝ) [Fact (0 < L)]
    {m α τ b : ℝ} (hm : 0 < m) (hα₀ : 0 < α) (hα : α < 1) (hτ : 0 < τ) (hb : 0 < b)
    (U Ubase : UnitTorusOperator) (hInv : IsUnit (1 - U*cutoffGreen m τ hm hτ))
    (hU : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ)
    (hReal : ∀ x, unitTorusL2Conjugation (U x) = U (unitTorusL2Conjugation x))
    (u : UnitTorusDomain) (f : EuclideanRealL2) (k : RareWeakPDETest)
    (hSupp : tsupport k.value ⊆ rareCenteredOpenCell L)
    (hu : unitTorusL2Conjugation (u : UnitTorusL2) = u)
    (hEq : screenedOperator m b hm hb Ubase u = rareUnitScaledSource L f) :
    let c := L^2
    let hc := sq_pos_of_pos (Fact.out : 0 < L)
    let m₀ := m/c
    let s := c*τ
    let hs := mul_pos hc hτ
    let B := U-Ubase
    let K := cutoffGreen m τ hm hτ
    let V := effectivePotential K U
    let S := terminalSmoothing α τ hα₀.le hτ
    let E := rareCenteredUnitRealification L
    let y := E u
    let fL := centeredTorusL2Embedding L (rareCenteredTorusRestriction L f)
    let Sₗ := rareCenteredSmoothing L (α*s) (mul_nonneg hα₀.le hs.le)
    let Cₗ := rareCenteredRealize (rareTorusCorrection L m₀ (c*b) (div_pos hm hc) (mul_pos hc hb))
    let Bₗ := rareCenteredRealize (((c⁻¹:ℝ):ℂ) • rareTransportOperator L B)
    let Wₗ := rareCenteredRealize (rareTransportOperator L ((1+K*V)*S))
    let Tₗ := rareCenteredRealize (rareScaledSmoothedPotential L m α τ hm hα₀.le hτ U)
    let Hₗ := rareCenteredRealize (rareTorusCompensatedHeat (L := L) α m₀ s hα hs)
    ⟪Sₗ k.negativeLaplacianAsLp,y⟫_ℝ + m₀*⟪Sₗ k.asLp,y⟫_ℝ + ⟪Sₗ k.asLp,Cₗ y⟫_ℝ =
      ⟪Sₗ k.asLp,fL⟫_ℝ - ⟪Wₗ k.asLp,Bₗ y⟫_ℝ + ⟪Tₗ k.asLp,Hₗ y⟫_ℝ +
        ⟪Wₗ k.asLp-Sₗ k.asLp,fL-Cₗ y⟫_ℝ := by
  intro c hc m₀ s hs B K V S E y fL Sₗ Cₗ Bₗ Wₗ Tₗ Hₗ
  let J (v : UnitTorusL2) := c⁻¹ • E v
  let Q := freeCorrection m b hm hb
  let W := (1+K*V)*S
  obtain ⟨q,hq,hqRes,hqMass⟩ := exists_rareCenteredWeakPDETest_unit_domain L m hm k hSupp
  have hK0 : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 L → k.asLp x = 0 := by
    filter_upwards [(MemLp.coeFn_toLp _ : ⇑k.asLp =ᵐ[volume] k.value)] with x hx hOut
    change k.asLp x = k.value x at hx
    rw [hx]
    by_contra hn
    exact hOut (rareCenteredOpenCell_subset L (hSupp (subset_tsupport _ hn)))
  have hE : E q = k.asLp := rareCenteredUnitRealification_eq_of_rescaling_restriction L q k.asLp hqRes hK0
  have hS : E (S q) = Sₗ k.asLp := by
    have h := rareCenteredUnitRealification_apply_transport L S q hq
    change rareCenteredRealize (rareTransportOperator L (terminalSmoothing α τ hα₀.le hτ)) (E q) = _ at h
    rw [rareCenteredRealize_transport_terminalSmoothing L hα₀.le hτ,hE] at h
    exact h.symm
  have hBare : ⟪E (S q),J (bareDomainOperator m u)⟫_ℝ =
      ⟪Sₗ k.negativeLaplacianAsLp,y⟫_ℝ + m₀*⟪Sₗ k.asLp,y⟫_ℝ :=
    rareCenteredWeakPDETest_bare_pairing_of_unit_domain L m hm hα₀ hτ k hSupp q u hq hqMass
  have hC : J (Q u) = Cₗ y := by
    change _ = rareCenteredRealize (rareTorusCorrection L m₀ (c*b) (div_pos hm hc) (mul_pos hc hb)) (E u)
    rw [rareTorusCorrection_eq_scaled_transport L hm hb]
    exact (rareCenteredScale_apply L Q u hu c⁻¹).symm
  have hB : J (B u) = Bₗ y := (rareCenteredScale_apply L B u hu c⁻¹).symm
  have hW : E (W q) = Wₗ k.asLp := by
    rw [← hE]
    exact (rareCenteredUnitRealification_apply_transport L W q hq).symm
  have hT : J ((S*V*S) q) = Tₗ k.asLp := by
    rw [← hE]
    change _ = rareCenteredRealize (((c:ℂ)⁻¹) • rareTransportOperator L (S*V*S)) (E q)
    rw [← Complex.ofReal_inv]
    exact (rareCenteredScale_apply L (S*V*S) q hq c⁻¹).symm
  have hH : E (rareCompensatedHeat α m τ hα hτ u) = Hₗ y := by
    change _ = rareCenteredRealize (rareTorusCompensatedHeat (L := L) α m₀ s hα hs) (E u)
    rw [← rareTorusCompensatedHeat_rescale L hα hτ]
    exact (rareCenteredUnitRealification_apply_transport L _ u hu).symm
  have hWS : E ((W-S) q) = Wₗ k.asLp-Sₗ k.asLp := by
    rw [ContinuousLinearMap.sub_apply,map_sub,hW,hS]
  have hF : J (rareUnitScaledSource L f) = fL := rareCenteredUnitRealification_scaledSource L f
  have hFree : J (rareUnitScaledSource L f-Q u) = fL-Cₗ y := by
    change c⁻¹ • E (rareUnitScaledSource L f-Q u) = _
    rw [map_sub,smul_sub]
    exact congrArg₂ (· - ·) hF hC
  have hEq' : screenedOperator m b hm hb (U-B) u = rareUnitScaledSource L f := by
    have hUB : U-B = Ubase := by dsimp only [B]; abel
    rw [hUB]
    exact hEq
  have h := rareCentered_exact_tested_equation L hm hα₀ hα hτ hb U B hInv hU hReal u
    (rareUnitScaledSource L f) q hu hq hEq'
  change ⟪E (S q),J (bareDomainOperator m u)⟫_ℝ + ⟪E (S q),J (Q u)⟫_ℝ =
    ⟪E (S q),J (rareUnitScaledSource L f)⟫_ℝ - ⟪E (W q),J (B u)⟫_ℝ +
      ⟪J ((S*V*S) q),E (rareCompensatedHeat α m τ hα hτ u)⟫_ℝ +
      ⟪E ((W-S) q),J (rareUnitScaledSource L f-Q u)⟫_ℝ at h
  rw [hBare,hS,hC,hF,hW,hB,hT,hH,hWS,hFree] at h
  exact h

end
end FixedMass
