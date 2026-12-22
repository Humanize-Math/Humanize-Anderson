import Critical.AnnulusWeakDerivative

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass Critical.Readout TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularWeakGaugeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 230000



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → Operator} {C : ℝ≥0} {z : E}



theorem Derivative.value {D : E →L[ℝ] Operator} (hd : Derivative V z D) (u : E)
    (x y : UnitTorusL2) : lineDeriv ℝ (coeff V x y) z u = ⟪D u x,y⟫_ℂ := by
  apply HasLineDerivAt.lineDeriv
  apply hasLineDerivAt_iff_tendsto_slope_zero.mpr
  exact (hd u x y).congr' (.of_forall fun t => coefficient_slope V x y u z t)

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {ν : Measure E} [IsFiniteMeasure ν]

theorem Rich.weak_derivative (h : Rich ν) (hf : LipschitzWith C V) :
    ∀ᵐ z ∂ν, ∃ D, ‖D‖ ≤ C ∧ Derivative V z D := by
  letI : SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  obtain ⟨S,hs,hd⟩ := TopologicalSpace.exists_countable_dense UnitTorusL2
  have hh : ∀ᵐ z ∂ν, ∀ x ∈ S, ∀ y ∈ S, LinearAt (coeff V x y) z :=
    (ae_ball_iff hs).mpr fun x _ => (ae_ball_iff hs).mpr fun y _ => h.linear (coeff_lip hf x y)
  exact hh.mono fun _ hz => derivative_of_matrix hf hd hz

theorem strongly_by_inner {X : Type*} [MeasurableSpace X] {T : X → UnitTorusL2}
    (h : ∀ y, Measurable (fun z => ⟪T z,y⟫_ℂ)) : StronglyMeasurable T := by
  let B := torusOperatorFourierBasis 1
  refine stronglyMeasurable_of_tendsto (atTop : Filter (Finset (Grid 4)))
    (f:=fun s z => ∑ i ∈ s, B.repr (T z) i • B i)
    (fun s => Finset.stronglyMeasurable_sum _ fun i _ => ?_)
    (tendsto_pi_nhds.mpr fun z => B.hasSum_repr (T z))
  have hh : Measurable (fun z => B.repr (T z) i) := by
    simpa only [Function.comp_def,inner_conj_symm,HilbertBasis.repr_apply_apply] using
      Complex.continuous_conj.measurable.comp (h (B i))
  exact hh.stronglyMeasurable.smul stronglyMeasurable_const

/-- A common realization for the directional operator derivatives,
exceptional set independent of the direction and the two test vectors. -/
structure Variation (ν : Measure E) (V : E → Operator) (C : ℝ≥0) where
  D : E → E →L[ℝ] Operator
  bound : ∀ z, ‖D z‖ ≤ C
  derivative : ∀ᵐ z ∂ν, Derivative V z (D z)
  measured : ∀ u x, StronglyMeasurable (fun z => D z u x)

theorem Rich.variation (h : Rich ν) (hf : LipschitzWith C V) : Nonempty (Variation ν V C) := by
  classical
  let P (z) := ∃ D, ‖D‖ ≤ C ∧ Derivative V z D
  obtain ⟨S,hs,hm,h₀⟩ := exists_measurable_superset_of_null (ae_iff.mp (h.weak_derivative hf))
  have hp (z) (hz : z ∉ S) : P z := by
    by_contra hn
    exact hz (hs hn)
  let D (z) : E →L[ℝ] Operator := if hz : z ∉ S then (hp z hz).choose else 0
  have he (z) (hz : z ∉ S) : ‖D z‖ ≤ C ∧ Derivative V z (D z) := by
    rw [show D z = (hp z hz).choose from dif_pos hz]
    exact (hp z hz).choose_spec
  refine ⟨⟨D,?_,?_,?_⟩⟩
  · intro z
    by_cases hz : z ∉ S
    · exact (he z hz).1
    rw [show D z = 0 from dif_neg hz,ContinuousLinearMap.opNorm_zero]
    exact C.property
  · have hh : ∀ᵐ z ∂ν, z ∉ S := by rw [ae_iff];simpa using h₀
    exact hh.mono fun z hz => (he z hz).2
  intro u x
  apply strongly_by_inner
  intro y
  have hh : (fun z => ⟪D z u x,y⟫_ℂ) =
      Sᶜ.indicator (fun z => lineDeriv ℝ (coeff V x y) z u) := by
    funext z
    by_cases hz : z ∉ S
    · rw [indicator_of_mem hz]
      exact ((he z hz).2.value u x y).symm
    rw [indicator_of_not_mem hz,show D z = 0 from dif_neg hz]
    simp
  rw [hh]
  exact (measured (coeff_lip hf x y) u).indicator hm.compl

end Critical.Tangent.Cylindrical
