import Critical.TangentFlowProduct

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


namespace Trace

theorem fixed (a : RealAxis.HeatSymbol) (t : ℝ) (c : ℂ) :
    Trace a t (fun _ => c) (fun _ => 0) := by
  refine ⟨differentiableAt_const _,?_⟩
  simp only [mul_zero,deriv_const]
  exact hasSum_zero

variable {f : ι → ℝ → ℂ} {g : ι → I → ℂ}

theorem finite_sum (h : ∀ i, Trace a t (f i) (g i)) (s : Finset ι) :
    Trace a t (fun u => ∑ i ∈ s, f i u) (fun k => ∑ i ∈ s, g i k) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using fixed a t 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Trace

/-- Product rule in a commutative monoid, in the order used for insertion of a
single slot. No quotient by a moment occurs when that moment vanishes. -/
theorem insert_terms {R : Type} [CommSemiring R] [DecidableEq ι]
    (X Y : ι → R) {s : Finset ι} {i : ι} (hi : i ∉ s) :
    (∑ j ∈ insert i s, (∏ l ∈ (insert i s).erase j, X l)*Y j) =
      Y i*(∏ l ∈ s, X l)+(X i)*(∑ j ∈ s, (∏ l ∈ s.erase j, X l)*Y j) := by
  rw [Finset.sum_insert hi,Finset.erase_insert hi,mul_comm (Y i),Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hn : i ≠ j := by rintro rfl; exact hi hj
  rw [Finset.erase_insert_of_ne hn,Finset.prod_insert (by simp [hi]),mul_assoc]

theorem Trace.finite_prod [DecidableEq ι] {f : ι → ℝ → ℂ} {g : ι → I → ℂ}
    (h : ∀ i, Trace a t (f i) (g i)) (s : Finset ι) :
    Trace a t (fun u => ∏ i ∈ s, f i u)
      (fun k => ∑ i ∈ s, (∏ j ∈ s.erase i, f j t)*g i k) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,Finset.prod_empty] using Trace.fixed a t 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    refine ((h i).mul ih).congr ?_
    intro k
    exact (insert_terms (fun j => f j t) (fun j => g j k) hi).symm

theorem Curve.unit (a : RealAxis.HeatSymbol) (t : ℝ) :
    Curve a t (1 : Ω → ℝ) (fun _ => 1) (fun _ => 0) := by
  have hs : speed (fun _ => (1 : Random Ω)) t = 0 := by
    funext z
    simp [speed]
  have h₀ : Guarded (1 : Ω → ℝ) 0 :=
    ⟨fun _ => zero_le_one,measurable_const,0,le_rfl,by simp⟩
  refine ⟨⟨fun _ => zero_le_one,measurable_const,1,zero_le_one,by simp⟩,hs.symm ▸ h₀,
    ⟨1,zero_le_one,?_⟩,fun _ => h₀,?_,?_⟩
  · exact .of_forall fun u => ⟨measurable_const,fun z =>
      ⟨differentiableAt_const _,by simp,by simp [speed]⟩⟩
  · intro z
    simp only [hs,Pi.zero_apply,mul_zero]
    exact hasSum_zero
  exact ⟨fun _ => 0,summable_zero,fun _ => le_rfl,by simp⟩

theorem Curve.finite_prod [DecidableEq ι] (h : ∀ i, Curve a t (A i) (U i) (F i))
    (s : Finset ι) :
    Curve a t (∏ i ∈ s, A i) (fun u => ∏ i ∈ s, U i u)
      (fun k => ∑ i ∈ s, (∏ j ∈ s.erase i, U j t)*F i k) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,Finset.prod_empty] using Curve.unit (Ω:=Ω) a t
  | @insert i s hi ih =>
    have he (k : I) := insert_terms (fun j => U j t) (fun j => F j k) hi
    simp only [Finset.prod_insert hi,he]
    exact (h i).product ih

end Critical.Tangent.Cubic
