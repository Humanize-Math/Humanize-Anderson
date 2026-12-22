import Critical.FastCurveLaw
import Critical.FastLimit

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastcurvelawFastLimitSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open scoped NNReal
local instance fastCurveWeakOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
  {R : ℝ → Ω → Op} {L : ℝ≥0} {r : ℝ}

namespace Tight

def complexTest (i j : I) : Op →L[ℝ] ℂ :=
  ((innerSL ℂ (torusOperatorMode 1 i)).comp
    (ContinuousLinearMap.apply ℂ E₀ (torusOperatorMode 1 j))).restrictScalars ℝ

theorem regular_set (hm : ∀ s ∈ Icc (0:ℝ) 1, Measurable (R s))
    (hl : ∀ z, LipschitzOnWith L (fun s => R s z) (Icc 0 1)) (F : Op →L[ℝ] ℝ)
    (hr : r ∈ Ioo (0:ℝ) 1) :
    MeasurableSet {z | DifferentiableAt ℝ (fun s => F (R s z)) r} := by
  have hh := scalar_set (f := fun s z => F (R s z))
    (fun s hs => F.measurable.comp (hm _ hs)) (fun z => F.lipschitz.comp_lipschitzOnWith (hl z))
  have he := hh.preimage (measurable_const (a := r) |>.prodMk measurable_id)
  simpa only [preimage_setOf_eq,hr,true_implies,id_eq] using he

theorem regular_ae (hm : ∀ s ∈ Icc (0:ℝ) 1, Measurable (R s))
    (hl : ∀ z, LipschitzOnWith L (fun s => R s z) (Icc 0 1)) (F : Op →L[ℝ] ℝ) :
    ∀ᵐ r : ℝ, ∀ᵐ z ∂μ, r ∈ Ioo (0:ℝ) 1 → DifferentiableAt ℝ (fun s => F (R s z)) r :=
  scalar_ae (fun _ hs => F.measurable.comp (hm _ hs))
    (fun z => F.lipschitz.comp_lipschitzOnWith (hl z))

def points (R : ℝ → Ω → Op) (r : ℝ) : Set Ω := {z | ∀ i j,
  DifferentiableAt ℝ (fun s => (coeff i j (R s z)).re) r ∧
  DifferentiableAt ℝ (fun s => (coeff i j (R s z)).im) r}

theorem points_meas (hm : ∀ s ∈ Icc (0:ℝ) 1, Measurable (R s))
    (hl : ∀ z, LipschitzOnWith L (fun s => R s z) (Icc 0 1))
    (hr : r ∈ Ioo (0:ℝ) 1) : MeasurableSet (points R r) := by
  simp only [points,setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    (regular_set hm hl (Complex.reCLM.comp (complexTest i j)) hr).inter
      (regular_set hm hl (Complex.imCLM.comp (complexTest i j)) hr)

theorem ae_points (hm : ∀ s ∈ Icc (0:ℝ) 1, Measurable (R s))
    (hl : ∀ z, LipschitzOnWith L (fun s => R s z) (Icc 0 1)) :
    ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 → ∀ᵐ z ∂μ, z ∈ points R r := by
  have hh (i j : I) := (regular_ae (μ := μ) hm hl (Complex.reCLM.comp (complexTest i j))).and
    (regular_ae (μ := μ) hm hl (Complex.imCLM.comp (complexTest i j)))
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hh i))] with r hr hs
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  filter_upwards [(hr i j).1,(hr i j).2] with z h₁ h₂
  exact ⟨h₁ hs,h₂ hs⟩

omit [MeasurableSpace Ω] in
theorem at_point {z : Ω} (h : z ∈ points R r) (i j : I) :
    DifferentiableAt ℝ (fun s => coeff i j (R s z)) r := by
  let f := fun u => coeff i j (R u z)
  have he : f = fun u => ((f u).re:ℂ) + ((f u).im:ℂ)*Complex.I :=
    funext fun _ => (Complex.re_add_im _).symm
  have hh := (Complex.ofRealCLM.differentiableAt.comp r (h i j).1).add
    ((Complex.ofRealCLM.differentiableAt.comp r (h i j).2).mul_const Complex.I)
  change DifferentiableAt ℝ f r
  rw [he]
  exact hh

end Tight
end Critical.LinearFlow.Meter

