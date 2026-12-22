import Critical.OuterQuadratic

/-! The second source has zero mean at every mode. Its uniform Fourier
variance costs only one power of 1 + log L. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (i : Cutoff)
  (G : KineticMatrix) (hG : matrixCube G (1/8))
local notation "a" => physical φ W i G hG
local notation "μ" => (P : Measure Ω)
local notation "e" => torusOperatorMode 1
local notation "I₀" => Setup.contraction (a) μ

theorem quadratic_centered (l : Grid 4) (x : Ω) :
    HasSum (fun j => ((a).coeff j : ℂ) * centeredPair P (monomial φ W i l) j x)
      (quadratic φ W i G hG l x - ∫ w, quadratic φ W i G hG l w ∂μ) :=
  centered_sum P (monomial φ W i l) _ _ (D := envelope φ W i G hG)
    (fun j => ξ_two_integrable φ W i j (l-j))
    (quadratic_series φ W i G hG l)
    (by simpa only [pow_one] using envelope_integrable φ W i G hG 1)
    (quadratic_partial φ W i G hG l) x

theorem quadratic_mean (l : Grid 4) :
    (∫ w, quadratic φ W i G hG l w ∂μ) =
      (I₀:ℂ) * ⟪e l,oneMode⟫_ℂ := by
  by_cases hl : l = 0
  · subst l
    rw [oneMode,inner_self_eq_norm_sq_to_K,(torusOperatorMode_orthonormal 1).norm_eq_one]
    simp only [map_one,one_pow,mul_one]
    unfold quadratic Setup.contraction
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun x => by
      dsimp only
      rw [show e 0 = oneMode from rfl,Setup.contraction_integrand (a) (φ.sample_real W i.ε),
        Complex.ofReal_re])
  rw [oneMode,(torusOperatorMode_orthonormal 1).inner_eq_zero hl,mul_zero]
  have hz (j : Grid 4) : (∫ x, monomial φ W i l j x ∂μ) = 0 :=
    raw_zero φ W i j (l-j) (by rw [add_comm,sub_add_cancel]; exact hl)
  obtain ⟨x,_⟩ := (show ∀ᵐ _ : Ω ∂μ, True from .of_forall fun _ => trivial).exists
  have hc := quadratic_centered φ W i G hG l x
  simp only [centeredPair,hz,sub_zero] at hc
  exact sub_eq_self.mp (hc.unique (quadratic_series φ W i G hG l x))

theorem centered_repr (l : Grid 4) (x : Ω) :
    (torusOperatorFourierBasis 1).repr ((a).centered I₀ x) l =
      quadratic φ W i G hG l x - ∫ w, quadratic φ W i G hG l w ∂μ := by
  rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,Setup.centered,
    inner_sub_right,inner_smul_right,quadratic_mean]
  rfl

theorem centered_variance {A B : ℝ} (h : Energy P (noise φ W i) i.ε A B)
    (hL : 1 ≤ i.length) :
    Variance P ((a).centered I₀) (fun _ => 2*B*Energy.allowance i.length A B) := by
  have hh (l) := centered_series P (monomial φ W i l) (a).coeff
    (fun x => (torusOperatorFourierBasis 1).repr ((a).centered I₀ x) l)
    (A := 2*B*Energy.allowance i.length A B)
    (fun k j => (wick_cross φ W i l k j).1)
    (fun x => by
      dsimp only
      rw [centered_repr φ W i G hG]
      exact quadratic_centered φ W i G hG l x)
    (fun t => by
      simp_rw [fun k j => (wick_cross φ W i l k j).2]
      exact Energy.pair_sum (show Energy P (noise φ W i) (a).i.ε A B from h) hL l t)
  exact ⟨fun l => (hh l).1,fun l => (hh l).2⟩

end Critical.Trajectory.FirstContact.Outer
