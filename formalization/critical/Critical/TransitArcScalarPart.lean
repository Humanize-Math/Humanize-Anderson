import Critical.TransitArcScalarProduct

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
local instance catalogue : Fintype (Setoid ι) := diagramPartitionsFintype ι
local instance blocks (p : Setoid ι) : Fintype (Quotient p) := Fintype.ofFinite (Quotient p)
abbrev Fiber (p : Setoid ι) (b : Quotient p) := {i : ι // Quotient.mk p i = b}

def moment (μ : Measure Ω) (p : Setoid ι) (b : Quotient p) (e : ι → Random Ω) :=
  ∫ ω, ∏ i : Fiber p b, e i.1 ω ∂μ

def part (μ : Measure Ω) (p : Setoid ι) (e : ι → Random Ω) :=
  ∏ b : Quotient p, moment μ p b e

omit [MeasurableSpace Ω] in
theorem updated [DecidableEq ι] (p : Setoid ι) (b : Quotient p) (i : Fiber p b)
    (X : ι → Random Ω) (Y : Random Ω) :
    (∏ j ∈ Finset.univ.erase i, X j.1)*Y =
      ∏ j : Fiber p b, update X i.1 Y j.1 := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  exact (update_of_ne (show j.1 ≠ i.1 from fun he =>
    Finset.ne_of_mem_erase hj (Subtype.ext he)) _ _).symm

theorem block_trace [DecidableEq ι] (h : ∀ i, Curve a t (A i) (U i) (F i))
    (p : Setoid ι) (b : Quotient p)
    (hi : Integrable (∏ j : Fiber p b, A j.1) μ) :
    Trace a t (fun s => moment μ p b (fun j => U j s))
      (fun k => ∑ i : Fiber p b, moment μ p b (update (fun j => U j t) i.1 (F i.1 k))) := by
  have hc := Curve.finite_prod (fun j : Fiber p b => h j.1) Finset.univ
  have hd := hc.mean hi
  simp only [avg,Finset.prod_apply] at hd
  refine hd.congr ?_
  intro k
  let X := fun j => U j t
  let W := fun (i : Fiber p b) => update X i.1 (F i.1 k)
  have he (i : Fiber p b) :
      (∏ j ∈ Finset.univ.erase i, U j.1 t)*F i.1 k = ∏ j : Fiber p b, W i j.1 :=
    updated p b i X (F i.1 k)
  have hm (i : Fiber p b) : Integrable (∏ j : Fiber p b, W i j.1) μ := by
    have hu (j : Fiber p b) : Guarded (A j.1) (W i j.1) := by
      unfold W
      by_cases hj : j.1 = i.1
      · rw [hj,update_self]
        exact (h i.1).piece k
      rw [update_of_ne hj]
      exact (h j.1).value
    have hg (S : Finset (Fiber p b)) : Guarded (∏ j ∈ S, A j.1) (∏ j ∈ S, W i j.1) := by
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty]
        exact (Curve.unit (Ω:=Ω) a t).value
      | @insert j S hj ih =>
        rw [Finset.prod_insert hj,Finset.prod_insert hj]
        exact (hu j).mul ih
    exact (hg _).integrable hi
  simp only [he,Finset.sum_apply]
  rw [integral_finset_sum Finset.univ (fun i _ => hm i)]
  simp only [moment,Finset.prod_apply,W,X]

end Ordered
end Critical.Tangent.Cubic
