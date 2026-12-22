import Critical.ShortCentral
import Critical.ShortWick

/-!
Kernel hypotheses for the short-time sign. The estimates are on
absolute masses localized at one endpoint. The leading distribution
is tested against arbitrary bounded functions of three slots.
-/
noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 90000
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {ν : Measure E} [IsProbabilityMeasure μ] [IsFiniteMeasure ν]

open HeatVectors

def price (N K : ℝ) := K*N^(-1/100:ℝ)*(N⁻¹)^2

variable {d : Random Ω} {r : Density μ ν} {w N K₀ ρ : ℝ}
  (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

structure Contractions (d : Random Ω) (r : Density μ ν)
    (hw : 0 < w) (z : Record.Box) (N K₀ ρ : ℝ) where
  h : Features d r
  centered : ∀ᵐ y ∂ν, (∫ x, r.w x y ∂μ) = 0
  b : ℝ
  leading : ρ/N ≤ b
  legs : Legs E
  ends : ∀ t : Ends, (∫ y, h.A y ∂legs.atPair t) =
    HeatVectors.profile w z t.1 * HeatVectors.profile w z t.2
  remainder : Triple E → ℝ
  decomposition : ∀ F : Triple E → ℝ, Slot F →
    (∫ p, F p * r.moment₃ p ∂(ν.prod ν).prod ν) =
      b^2 * w^8 * (∫ p, legs.six F p ∂green hw z) +
        ∫ p, F p * remainder p ∂(ν.prod ν).prod ν
  central : Anchor ((ν.prod ν).prod ν) (slotProd (slotProd h.A h.A) h.A)
    remainder (price N K₀) (fun p => p.1.1)
  fourth : Anchor ((ν.prod ν).prod (ν.prod ν)) (slotProd (slotProd h.A h.A) h.R)
    r.connected (price N K₀) (fun p => p.1.1)
  mixed : Anchor ((ν.prod ν).prod ν) (slotProd (slotProd h.A h.A) h.L)
    r.moment₃ (price N K₀) (fun p => p.1.1)

theorem Contractions.cumulants (c : Contractions d r hw z N K₀ ρ)
    (he : d.K = HeatVectors.K w z) :
    d.Cumulants μ (ψCube hw h₁ z) N K₀ ρ := by
  refine ⟨⟨c.b,c.leading,?_⟩,?_,?_⟩
  · have hs := (c.h.test_A.prod c.h.test_A).prod c.h.test_A
    rw [c.h.cubic_eq,c.decomposition _ hs,he,cube_contraction]
    have hh := c.legs.contraction _ _ c.ends
    simp_rw [hh, mul_assoc (6:ℝ)]
    rw [integral_const_mul]
    refine le_trans (le_of_eq ?_) c.central.bound
    congr 1
    ring
  · rw [c.h.connected_eq]
    exact c.fourth.bound
  · rw [c.h.linear_eq c.centered]
    exact c.mixed.bound

/-- The auxiliary space may carry diagonal mass as well as a spatial
density. Its size, and the bound used for Fubini, need not be uniform. -/
def KernelTests (d : Random Ω) (μ : Measure Ω) (hw : 0 < w)
    (z : Record.Box) (N K₀ ρ : ℝ) : Prop :=
  ∃ (E : Type) (_ : MeasurableSpace E) (ν : Measure E) (_ : IsFiniteMeasure ν)
    (r : Density μ ν), Nonempty (Contractions d r hw z N K₀ ρ)

theorem KernelTests.cumulants (c : KernelTests d μ hw z N K₀ ρ)
    (he : d.K = HeatVectors.K w z) :
    d.Cumulants μ (ψCube hw h₁ z) N K₀ ρ := by
  obtain ⟨E,m,ν,hν,r,⟨hc⟩⟩ := c
  exact hc.cumulants hw h₁ z he

end Critical.ShortTest
