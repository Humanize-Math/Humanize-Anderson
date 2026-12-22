import Critical.TransitArcScalarChain

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology Function
open scoped FixedMass InnerProductSpace ComplexConjugate Classical
set_option maxHeartbeats 480000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}
variable {ι : Type} {A : ι → Ω → ℝ} {U : ι → ℝ → Random Ω}
    {F : ι → I → Random Ω}


namespace Ordered
variable [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure μ]
variable {B : Ω → ℝ} {Y : ℝ → Channels Ω}

/-- Product expansion of a physical Fourier slot, before applying support
conditions or estimating the heat contraction. -/
theorem equations (h : Equation μ a t B Y) (p q : ι → I) :
    let V := fun u i => Y u (p i) (q i)
    let L := fun i k => Y t (p i) k
    let R := fun i k => Y t k (q i)
    Trace a t (fun u => raw μ (V u)) (fun k => ∑ i,
      orderedCumulantSplitSource μ (values (V t)) i (L i k).value (R i k).value) ∧
    Trace a t (fun u => linear μ (V u)) (fun k => ∑ i,
      joined μ (V t) i (L i k) (R i k)) := by
  intro V L R
  let X := fun i u => V u i
  let F := fun i k => (L i k).chain (R i k)
  have he (i : ι) : Jet μ a t B (X i) (F i) := h.rows _ _
  constructor
  · refine (raw_trace he).congr ?_
    intro k
    exact Finset.sum_congr rfl fun i _ => raw_chain (V t) i (L i k) (R i k)
  refine (linear_trace he).congr ?_
  intro k
  apply Finset.sum_congr rfl
  intro i _
  exact linear_chain (X:=V t) (L:=L i k) (R:=R i k)
    (fun j => (he j).value.value) (h.rows _ _).value.value (h.rows _ _).value.value
    (h.rows _ _).tangent.value (h.rows _ _).tangent.value (he i).mark i

end Ordered
end Critical.Tangent.Cubic
