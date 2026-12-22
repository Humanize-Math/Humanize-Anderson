import Critical.TransitArcScalarPart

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
variable [Fintype ι] [DecidableEq ι]
local instance catalogue' : Fintype (Setoid ι) := diagramPartitionsFintype ι
local instance blocks' (p : Setoid ι) : Fintype (Quotient p) := Fintype.ofFinite (Quotient p)

theorem part_fact (p : Setoid ι) (b : Quotient p) (i : Fiber p b)
    (X : ι → Random Ω) (Y : Random Ω) :
    part μ p (update X i.1 Y) =
      (∏ c ∈ Finset.univ.erase b, moment μ p c X)*moment μ p b (update X i.1 Y) := by
  unfold part
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ b)]
  congr 1
  apply Finset.prod_congr rfl
  intro c hc
  apply integral_congr_ae
  refine .of_forall fun ω => Finset.prod_congr rfl fun j _ => ?_
  have hne : j.1 ≠ i.1 := by
    intro he
    exact (Finset.ne_of_mem_erase hc) (j.2.symm.trans ((congrArg (Quotient.mk p) he).trans i.2))
  exact congrFun (update_of_ne hne Y X) ω

theorem part_trace (h : ∀ i, Curve a t (A i) (U i) (F i))
    (p : Setoid ι) (hi : ∀ b : Quotient p, Integrable (∏ j : Fiber p b, A j.1) μ) :
    Trace a t (fun s => part μ p (fun j => U j s))
      (fun k => ∑ i, part μ p (update (fun j => U j t) i (F i k))) := by
  refine (Trace.finite_prod (fun b => block_trace h p b (hi b)) Finset.univ).congr ?_
  intro k
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_sigma']
  exact (Finset.sum_congr rfl fun i _ =>
    (part_fact (μ:=μ) p i.1 i.2 (fun j => U j t) (F i.2.1 k)).symm).trans
    ((Equiv.sigmaFiberEquiv (Quotient.mk p)).sum_comp
      (fun i => part μ p (update (fun j => U j t) i (F i k))))

theorem hierarchy (h : ∀ i, Curve a t (A i) (U i) (F i))
    (hi : ∀ p : Setoid ι, ∀ b : Quotient p, Integrable (∏ j : Fiber p b, A j.1) μ) :
    Trace a t (fun s => uvOrderedCumulant μ (fun j => U j s))
      (fun k => ∑ i, uvOrderedCumulant μ (update (fun j => U j t) i (F i k))) := by
  refine (Trace.finite_sum (fun p =>
    (part_trace h p (hi p)).scale (diagramPartitionWeight p : ℂ)) Finset.univ).congr ?_
  intro k
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

end Ordered
end Critical.Tangent.Cubic
