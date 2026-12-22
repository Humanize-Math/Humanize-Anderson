import Critical.TransitArcScalarHierarchy
import Critical.TangentFlowSpaceFormal
import Critical.TangentFlowTriple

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
local instance catalogueAdd : Fintype (Setoid ι) := diagramPartitionsFintype ι
local instance blocksAdd (p : Setoid ι) : Fintype (Quotient p) := Fintype.ofFinite (Quotient p)

variable {X : ι → Random Ω} {Y Z : Random Ω} {B : Ω → ℝ}

theorem moment_update (p : Setoid ι) (b : Quotient p) (j : Fiber p b)
    (X : ι → Random Ω) (Y : Random Ω) :
    moment μ p b (update X j.1 Y) =
      avg μ ((∏ i ∈ Finset.univ.erase j, X i.1)*Y) := by
  rw [updated]
  simp only [moment,avg,Finset.prod_apply]

theorem part_add (hx : ∀ i, Guarded 1 (X i)) (hy : Guarded B Y) (hz : Guarded B Z)
    (hb : Integrable B μ) (p : Setoid ι) (i : ι) :
    part μ p (update X i (Y+Z)) = part μ p (update X i Y) + part μ p (update X i Z) := by
  let b := Quotient.mk p i
  let j : Fiber p b := ⟨i,rfl⟩
  have hh (S : Finset (Fiber p b)) : Guarded 1 (∏ k ∈ S, X k.1) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact ⟨fun _ => zero_le_one,measurable_const,1,zero_le_one,by simp⟩
    | @insert k S hk ih =>
      rw [Finset.prod_insert hk]
      simpa only [one_mul] using (hx k.1).mul ih
  have hg := hh (Finset.univ.erase j)
  have he : Integrable ((1 : Ω → ℝ) * B) μ := by simpa only [one_mul] using hb
  have h₀ (W : Random Ω) : part μ p (update X i W) =
      (∏ c ∈ Finset.univ.erase b, moment μ p c X)*avg μ ((∏ l ∈ Finset.univ.erase j, X l.1)*W) :=
    (part_fact p b j X W).trans (congrArg (fun z => (∏ c ∈ Finset.univ.erase b, moment μ p c X) * z) (moment_update p b j X W))
  rw [h₀,h₀,h₀,mul_add,avg_add ((hg.mul hy).integrable he) ((hg.mul hz).integrable he),mul_add]

theorem update_add (hx : ∀ i, Guarded 1 (X i)) (hy : Guarded B Y) (hz : Guarded B Z)
    (hb : Integrable B μ) (i : ι) :
    uvOrderedCumulant μ (update X i (Y+Z)) =
      uvOrderedCumulant μ (update X i Y) + uvOrderedCumulant μ (update X i Z) := by
  unfold uvOrderedCumulant
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← mul_add]
  exact congrArg (fun z : ℂ => (diagramPartitionWeight p : ℂ)*z) (part_add hx hy hz hb p i)

end Ordered
end Critical.Tangent.Cubic
