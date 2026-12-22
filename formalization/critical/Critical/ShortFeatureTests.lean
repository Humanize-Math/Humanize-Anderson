import Critical.ShortFeatureSix
import Critical.ShortFeatureReal

/-! The three scalar estimates on the actual physical kernel.
All six heat legs, the reference measure, the centering and the
leading-density identity are fixed before imposing the bounds. -/
noncomputable section
namespace Critical.ShortTest.HeatVectors
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)


variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (r : Density μ endpointLaw) (a : ℝ)

def residual₃ (p : Triple Ends) :=
  r.moment₃ p - a^2*w^8 * leadingDensity hw z p

theorem split_third (F : Triple Ends → ℝ) (hf : Slot F) :
    (∫ p, F p * r.moment₃ p ∂tripleLaw) =
      a^2*w^8 * (∫ p, (heatPair hw).six F p ∂green hw z) +
        ∫ p, F p * residual₃ hw z r a p ∂tripleLaw := by
  have hm : Integrable r.moment₃ tripleLaw := r.mean_three
  have ht := leading_integrable hw z
  have hs (p) : F p * residual₃ hw z r a p =
      F p * r.moment₃ p - a^2*w^8 * (F p * leadingDensity hw z p) := by
    unfold residual₃
    ring
  simp_rw [hs]
  rw [integral_sub (hf.int hm) ((hf.int ht).const_mul _),
    integral_const_mul,leading_action hw z hf]
  ring

end Critical.ShortTest.HeatVectors

namespace Critical.ShortTest.ShortAt
open FixedMass PAM4D MeasureTheory Modes Readout Shield.Alarm Filter
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (y' : ShortAt b (N^(1/50:ℝ)*w))

open HeatVectors
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box) (μ : Measure (Ω × ℝ))
  [IsProbabilityMeasure μ]

def rawDensity := physicalDensity hw μ (y.random hw h₁ z) (y.V_bound hw h₁ z)
local notation "r₀" => y.rawDensity hw h₁ z μ
local notation "e₀" => y.heated hw h₁ z
local notation "f₀" => preProfile hw h₁ z

def rawFeatures (hr : y.RealField) : Features (e₀) (r₀) :=
  actualFeatures hw z μ (y.random hw h₁ z) (y.V_bound hw h₁ z) (hr.field hw h₁ z)
    (stripped hw (Real.rpow_pos_of_pos (zero_lt_one.trans_le b.param.hn) (1/50:ℝ)) z) (f₀)

def edgeA (p : Ends) := (⟪f₀,edgeTest hw z (f₀) p⟫_ℂ).re
def edgeR (p : Ends × Ends) := (e₀).form (edgeTest hw z (f₀) p.1) (edgeTest hw z (f₀) p.2)
def edgeL (p : Ends) := (e₀).form ((e₀).mean μ) (edgeTest hw z (f₀) p) +
    (e₀).form (edgeTest hw z (f₀) p) ((e₀).mean μ)

local notation "AA" => slotProd (edgeA hw h₁ z) (edgeA hw h₁ z)

structure Anchors (K₀ ρ : ℝ) where
  a : ℝ
  leading : ρ/N ≤ a
  central : Anchor tripleLaw (slotProd AA (edgeA hw h₁ z))
    (residual₃ hw z (r₀) a) (ShortTest.price N K₀) (fun p => p.1.1)
  fourth : Anchor ((endpointLaw.prod endpointLaw).prod (endpointLaw.prod endpointLaw))
    (slotProd AA (y.edgeR hw h₁ z)) (r₀).connected (ShortTest.price N K₀) (fun p => p.1.1)
  mixed : Anchor tripleLaw (slotProd AA (y.edgeL hw h₁ z μ)) (r₀).moment₃
    (ShortTest.price N K₀) (fun p => p.1.1)

variable {y hw h₁ z μ} {K₀ ρ : ℝ}

theorem Anchors.tests (a : y.Anchors hw h₁ z μ K₀ ρ) (hr : y.RealField) :
    KernelTests (y.heated hw h₁ z) μ hw z N K₀ ρ := by
  refine ⟨Ends,inferInstance,endpointLaw,inferInstance,y.rawDensity hw h₁ z μ,
    ⟨⟨y.rawFeatures hw h₁ z μ hr,?_,a.a,a.leading,heatPair hw,?_,residual₃ hw z _ a.a,
      split_third hw z _ a.a,a.central,a.fourth,a.mixed⟩⟩⟩
  · exact .of_forall (physicalDensity_center hw μ (y.random hw h₁ z) (y.V_bound hw h₁ z))
  · exact edge_profile hw h₁ z

end Critical.ShortTest.ShortAt
