import Critical.TransitArcScalarHierarchy
import Critical.TangentFlowEquation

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

def raw (μ : Measure Ω) (X : ι → Slot Ω) :=
  uvOrderedCumulant μ (fun j => (X j).value)

def markedAt (μ : Measure Ω) (X : ι → Slot Ω) (i : ι) :=
  uvOrderedCumulant μ (fun j => if j = i then (X j).tangent else (X j).value)

def linear (μ : Measure Ω) (X : ι → Slot Ω) := ∑ i, markedAt μ X i

variable [IsFiniteMeasure μ] {X : ι → ℝ → Slot Ω} {Y : ι → I → Slot Ω}
    {B : Ω → ℝ}

theorem raw_trace (h : ∀ i, Jet μ a t B (X i) (Y i)) :
    Trace a t (fun s => raw μ (fun j => X j s))
      (fun k => ∑ i, raw μ (update (fun j => X j t) i (Y i k))) := by
  have hh (p : Setoid ι) (b : Quotient p) :
      Integrable (∏ _j : Fiber p b, (1 : Ω → ℝ)) μ := by
    simp only [Finset.prod_const_one]
    exact integrable_const _
  refine (hierarchy (fun i => (h i).value) hh).congr ?_
  intro k
  apply Finset.sum_congr rfl
  intro i _
  unfold raw
  apply congrArg (uvOrderedCumulant μ)
  funext j
  by_cases hj : j = i
  · subst j; rw [update_self,update_self]
  rw [update_of_ne hj,update_of_ne hj]

theorem single_trace (h : ∀ i, Jet μ a t B (X i) (Y i)) (i : ι) :
    Trace a t (fun s => markedAt μ (fun j => X j s) i)
      (fun k => ∑ j, markedAt μ (update (fun l => X l t) j (Y j k)) i) := by
  let G := fun j => if j = i then B else (1 : Ω → ℝ)
  let Z := fun j s => if j = i then (X j s).tangent else (X j s).value
  let W := fun j k => if j = i then (Y j k).tangent else (Y j k).value
  have hc (j) : Curve a t (G j) (Z j) (W j) := by
    by_cases hj : j = i
    · simpa only [G,Z,W,if_pos hj] using (h j).tangent
    simpa only [G,Z,W,if_neg hj] using (h j).value
  have hh (p : Setoid ι) (b : Quotient p) :
      Integrable (∏ j : Fiber p b, G j.1) μ := by
    by_cases hb : Quotient.mk p i = b
    · let q : Fiber p b := ⟨i,hb⟩
      rw [Finset.prod_eq_single_of_mem q (Finset.mem_univ _)]
      · simpa only [G,q,if_true] using (h i).mark
      intro j _ hj
      exact if_neg (show j.1 ≠ i from fun he => hj (Subtype.ext he))
    have he (j : Fiber p b) : G j.1 = 1 :=
      if_neg (show j.1 ≠ i from fun h' => hb ((congrArg (Quotient.mk p) h').symm.trans j.2))
    simp only [he,Finset.prod_const_one]
    exact integrable_const _
  refine (hierarchy hc hh).congr ?_
  intro k
  apply Finset.sum_congr rfl
  intro j _
  unfold markedAt
  apply congrArg (uvOrderedCumulant μ)
  funext l
  by_cases hl : l = j
  · subst l; rw [update_self,update_self]
  rw [update_of_ne hl,update_of_ne hl]

theorem linear_trace (h : ∀ i, Jet μ a t B (X i) (Y i)) :
    Trace a t (fun s => linear μ (fun j => X j s))
      (fun k => ∑ i, linear μ (update (fun j => X j t) i (Y i k))) := by
  refine (Trace.finite_sum (single_trace h) Finset.univ).congr ?_
  intro k
  exact Finset.sum_comm

end Ordered
end Critical.Tangent.Cubic
