import FixedMass.RareBesselNeumannBootstrap
import FixedMass.RareSeriesWeakEquation

/-! The exact marked weak tests and the heat defect imply the limiting
form-domain inequality in Proposition 7.1. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 650000
set_option maxRecDepth 3000

theorem rare_marked_form_energy_of_limit_tests
    (hSobolev : TalentiSharpSobolev4)
    (u f : EuclideanRealL2) (L : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (hRate : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖rareEuclideanHeatAtTime t u-u‖ ≤ C*t^β)
    (h : Coordinates 4 → ℝ) (hh : MemLp h 2 volume)
    (B : ℕ → Coordinates 4 → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hB₀ : ∀ n, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), 0 ≤ B n x)
    (hB : ∀ n, Integrable (fun x => B n x*u x))
    (hSum : Summable (fun n => ∫ x,‖B n x*u x‖))
    (hEq : ∀ k : RareWeakPDETest,
      ⟪k.negativeLaplacianAsLp,u⟫_ℝ + ⟪k.asLp,L u⟫_ℝ - (∫ x,h x*k.value x*u x) +
        (∑' i, μ*(∫ x,k.value x*B i x*u x)) = ⟪k.asLp,f⟫_ℝ) :
    ∃ du : Fin 4 → EuclideanRealL2, hasWeakGradient4 u (fun i => du i) ∧
      Integrable (fun x => rareSummedAddedPotential B x*(u x)^2) ∧
      gradientEnergy4 (fun i => du i)+(∫ x,(L u) x*u x)-(∫ x,h x*(u x)^2)+
        μ*(∫ x,rareSummedAddedPotential B x*(u x)^2) ≤ ∫ x,f x*u x := by
  let F : EuclideanRealL2 := f-L u
  let B₀ := rareSummedAddedPotential B
  have hBu := integrable_rareSummedAddedPotential_mul B u hB hSum
  have hNonneg : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), 0 ≤ B₀ x := by
    filter_upwards [ae_all_iff.2 hB₀] with x hx
    exact tsum_nonneg hx
  have hPDE₀ := hasWeakNegativeLaplacian4_of_marked_limit_tests u f L h hh B μ hB hSum hEq
  have hF : ⇑F =ᵐ[(volume : Measure (Coordinates 4))] fun x => f x-(L u) x := Lp.coeFn_sub f (L u)
  have hPDE : hasWeakNegativeLaplacian4 u (fun x => F x+rareFormFirstSource h B₀ μ u x) := by
    intro k
    rw [hPDE₀ k]
    apply integral_congr_ae
    filter_upwards [hF] with x hx
    change (f x-(L u) x+h x*u x-μ*B₀ x*u x)*k.value x =
      (F x+rareFormFirstSource h B₀ μ u x)*k.value x
    rw [hx,rareFormFirstSource]
    ring
  obtain ⟨du,hWeak,hBU₂,hEnergy⟩ :=
    rare_form_energy_of_heat_rate_weakEquation hSobolev u F hC hβ hRate h B₀ hh hμ hNonneg hBu hPDE
  have hFu : (∫ x,F x*u x) = (∫ x,f x*u x)-(∫ x,(L u) x*u x) := by
    have hf : Integrable (fun x => f x*u x) := (Lp.memLp f).integrable_mul (Lp.memLp u)
    have hL : Integrable (fun x => (L u) x*u x) := (Lp.memLp (L u)).integrable_mul (Lp.memLp u)
    rw [← integral_sub hf hL]
    apply integral_congr_ae
    filter_upwards [hF] with x hx
    change F x*u x = f x*u x-(L u) x*u x
    rw [hx,sub_mul]
  rw [hFu] at hEnergy
  exact ⟨du,hWeak,hBU₂,by linarith only [hEnergy]⟩

end FixedMass
