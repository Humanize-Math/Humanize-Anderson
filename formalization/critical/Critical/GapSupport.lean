import Critical.GapIMS
import Critical.GapPartition

/-!
# Locality and saturation for a spatial screening mask

The kernel of the truncated heat does not connect the partition support
to the complement of the enlarged cube. At a center where every point
sampled by the averaging density is active, the clipped jitter leaves
the average in the upper plateau of the final cutoff.
-/

noncomputable section
namespace Critical.Screen
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

structure Spread (Φ : UnitTorusOperator) (S E : Set UnitTorus) where
  N : UnitTorus × UnitTorus → ℂ
  B : ℝ
  measurable : Measurable N
  nonneg : 0 ≤ B
  bounded : ∀ z, ‖N z‖ ≤ B
  operator : Φ = boundedIntegralKernelOperator measurable nonneg bounded
  small : MeasurableSet S
  large : MeasurableSet E
  support : ∀ x ∉ E, ∀ y ∈ S, N (x,y) = 0

namespace Spread
variable {Φ : UnitTorusOperator} {S E : Set UnitTorus} (h : Spread Φ S E)
include h

theorem vanish (u : UnitTorusL2)
    (hu : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ S → u x = 0) :
    ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ E → (Φ u) x = 0 := by
  rw [h.operator]
  filter_upwards [boundedIntegralKernelOperator_coe h.measurable h.nonneg h.bounded u]
    with x hx
  intro he
  rw [hx,boundedIntegralKernelFn]
  refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℂ)) ?_) (integral_zero _ _)
  filter_upwards [hu] with y hy
  by_cases hs : y ∈ S
  · rw [h.support x he y hs,zero_mul]
  · rw [hy hs,mul_zero]

theorem exterior (u : UnitTorusL2)
    (hu : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ S → u x = 0) :
    (∫ x in Eᶜ, ‖(Φ u) x‖^2 ∂(volume : Measure UnitTorus)) = 0 := by
  refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℝ)) ?_) (integral_zero _ _)
  filter_upwards [ae_restrict_of_ae (h.vanish u hu),ae_restrict_mem h.large.compl]
    with x hx he
  simp [hx he]

/-- On a localized test the smoothed vector loses no mass to a mask
which is identically one throughout its enlarged support. -/
theorem no_loss (u : UnitTorusL2)
    (hu : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ S → u x = 0)
    (m : C(UnitTorus, ℝ)) (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) 1) (he : ∀ x ∈ E, m x = 1) :
    loss (multiplication m) (Φ u) = 0 :=
  le_antisymm ((multiplication_loss m hm E h.large he (Φ u)).trans_eq (h.exterior u hu))
    ((multiplication_mask m hm).loss_nonneg _)

end Spread

/-- The density is given in two variables to handle all translates on
the periodized cube. Only its mass and support enter the plateau test. -/
structure Activation (m : C(UnitTorus, ℝ)) where
  ρ : UnitTorus × UnitTorus → ℝ
  F : UnitTorus → ℝ
  j₀ : UnitTorus → ℝ
  ψ : ℝ → ℝ
  convolution : ∀ x, m x =
    ψ ((∫ y, ρ (x,y)*F y ∂(volume : Measure UnitTorus)) + j₀ x)
  unit : ∀ x, (∫ y, ρ (x,y) ∂(volume : Measure UnitTorus)) = 1
  floor : ∀ x, -1/8 ≤ j₀ x
  plateau : ∀ s, 3/4 < s → ψ s = 1

namespace Activation
variable {m : C(UnitTorus, ℝ)} (a : Activation m)

theorem saturate (x : UnitTorus) (h : ∀ y, a.ρ (x,y) ≠ 0 → a.F y = 1) :
    m x = 1 := by
  have he : (∫ y, a.ρ (x,y)*a.F y ∂(volume : Measure UnitTorus)) = 1 := by
    refine Eq.trans (integral_congr_ae ?_) (a.unit x)
    refine .of_forall fun y => ?_
    by_cases hy : a.ρ (x,y) = 0
    · simp [hy]
    · simp [h y hy]
  rw [a.convolution,he]
  exact a.plateau _ (by linarith only [a.floor x])

/-- T is the set of centers involved in the convolution on E. -/
theorem saturate_on {E T : Set UnitTorus}
    (hρ : ∀ x ∈ E, ∀ y ∉ T, a.ρ (x,y) = 0) (hF : ∀ y ∈ T, a.F y = 1) :
    ∀ x ∈ E, m x = 1 := by
  intro x hx
  exact a.saturate x fun y hy => hF y (Classical.byContradiction fun h => hy (hρ x hx y h))

/-- The Rayleigh cutoff alone suffices when its argument is below 5δ.
No assumption on the second test is needed in this case. -/
theorem rayleigh {E T : Set UnitTorus} {δ : ℝ}
    (u score : UnitTorus → ℝ) (v : ℝ → ℝ)
    (hρ : ∀ x ∈ E, ∀ y ∉ T, a.ρ (x,y) = 0)
    (hF : ∀ y, a.F y = u y + (1-u y)*v (score y))
    (hv : ∀ q < 5*δ, v q = 1) (hlow : ∀ y ∈ T, score y < 5*δ) :
    ∀ x ∈ E, m x = 1 := by
  apply a.saturate_on hρ
  intro y hy
  rw [hF,hv _ (hlow y hy)]
  ring

end Activation
end Critical.Screen
