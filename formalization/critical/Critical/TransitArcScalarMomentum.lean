import Critical.TransitArcScalarJet
import Critical.TangentThirdShift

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
variable [Fintype ι]
local instance phaseParts : Fintype (Setoid ι) := diagramPartitionsFintype ι
local instance phaseBlocks (p : Setoid ι) : Fintype (Quotient p) := Fintype.ofFinite (Quotient p)

variable {D : Type} [MeasurableSpace D] {r : Action μ D}
variable {p q : ι → I} {V : ι → Random Ω}

omit [Fintype ι] in
theorem phase_prod (h : ∀ i, r.Frequency (p i) (q i) (V i)) (S : Finset ι) :
    r.Frequency (∑ i ∈ S, p i) (∑ i ∈ S, q i) (∏ i ∈ S, V i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,Finset.prod_empty]
    exact ⟨fun _ => 1,measurable_const,rfl,fun _ _ => rfl⟩
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i).mul ih

theorem momentum_part (h : ∀ i, r.Frequency (p i) (q i) (V i))
    (s : Setoid ι) (hne : part μ s V ≠ 0) : ∑ i, p i = ∑ i, q i := by
  have hh (b : Quotient s) : ∑ i : Fiber s b, p i.1 = ∑ i : Fiber s b, q i.1 := by
    by_contra ht
    have hu := (phase_prod (fun j : Fiber s b => h j.1) Finset.univ).vanish ht
    simp only [avg,Finset.prod_apply] at hu
    exact hne (Finset.prod_eq_zero (Finset.mem_univ b) (show moment μ s b V = 0 from hu))
  have hs (f : ι → I) : (∑ b : Quotient s, ∑ i : Fiber s b, f i.1) = ∑ i, f i := by
    rw [← Fintype.sum_sigma']
    exact (Equiv.sigmaFiberEquiv (Quotient.mk s)).sum_comp f
  rw [← hs p,← hs q]
  exact Finset.sum_congr rfl fun b _ => hh b

theorem momentum (h : ∀ i, r.Frequency (p i) (q i) (V i))
    (hne : uvOrderedCumulant μ V ≠ 0) : ∑ i, p i = ∑ i, q i := by
  by_contra he
  apply hne
  refine Finset.sum_eq_zero fun s _ => ?_
  have hz : part μ s V = 0 := by
    by_contra hn
    exact he (momentum_part h s hn)
  exact mul_eq_zero_of_right _ hz

end Ordered
end Critical.Tangent.Cubic
