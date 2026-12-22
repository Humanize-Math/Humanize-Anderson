import FixedMass.PhysicalInverseLocalAnalytic
import FixedMass.ScreeningMultiplication

/-! Borel dependence of the analytic comparison on the residual
untruncated potential, without a uniform bound on that field. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalLocalAnalyticMeasurable_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem measurable_boundedPerturbedDomainInverse_of_apply_envelope
    {Ω : Type*} [MeasurableSpace Ω] (m : ℝ) (hm : 0 < m)
    (V : Ω → UnitTorusOperator) (A : Ω → ℝ)
    (hA : Measurable A) (hV : ∀ p, ‖V p‖ ≤ A p)
    (hOp : ∀ u, Measurable (fun p ↦ V p u)) :
    Measurable (fun p ↦ boundedPerturbedDomainInverse m hm (V p)) := by
  classical
  let S (n : ℕ) := {p : Ω | A p ≤ (n : ℝ)}
  let Vₙ (n : ℕ) (p : Ω) : UnitTorusOperator := if p ∈ S n then V p else 0
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_le hA measurable_const
  have hNorm (n : ℕ) (p : Ω) : ‖Vₙ n p‖ ≤ (n : ℝ) := by
    by_cases h : p ∈ S n
    · rw [show Vₙ n p = V p from if_pos h]
      exact (hV p).trans h
    · rw [show Vₙ n p = 0 from if_neg h,norm_zero]
      exact Nat.cast_nonneg _
  have hVM (n : ℕ) (u : UnitTorusL2) : Measurable (fun p ↦ Vₙ n p u) := by
    have hEq : (fun p ↦ Vₙ n p u) = (S n).indicator (fun p ↦ V p u) := by
      funext p
      by_cases hp : p ∈ S n
      · rw [indicator_of_mem hp,show Vₙ n p = V p from if_pos hp]
      · rw [indicator_of_not_mem hp,show Vₙ n p = 0 from if_neg hp,ContinuousLinearMap.zero_apply]
    rw [hEq]
    exact (hOp u).indicator (hS n)
  have hM (n : ℕ) : Measurable (fun p ↦ boundedPerturbedDomainInverse m hm (Vₙ n p)) := by
    have hc := measurable_mul_bareGreen_of_apply (Vₙ n) (Nat.cast_nonneg n) (hNorm n) (hVM n) m hm
    change Measurable (fun p ↦ bareGreen m hm * Ring.inverse (1+Vₙ n p*bareGreen m hm))
    exact (continuous_const.mul continuous_id).measurable.comp
      (measurable_unitTorusOperator_inverse.comp ((continuous_const.add continuous_id).measurable.comp hc))
  intro T hT
  have hEq : (fun p ↦ boundedPerturbedDomainInverse m hm (V p)) ⁻¹' T =
      ⋃ n : ℕ, S n ∩ (fun p ↦ boundedPerturbedDomainInverse m hm (Vₙ n p)) ⁻¹' T := by
    ext p
    simp only [mem_preimage,mem_iUnion,mem_inter_iff]
    constructor
    · intro hp
      obtain ⟨n,hn⟩ := exists_nat_ge (A p)
      exact ⟨n,hn,by rwa [show Vₙ n p = V p from if_pos hn]⟩
    · rintro ⟨n,hn,hp⟩
      rwa [show Vₙ n p = V p from if_pos hn] at hp
  rw [hEq]
  exact MeasurableSet.iUnion fun n ↦ (hS n).inter (hM n hT)

private theorem measurable_sub_complex_smul_const
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℂ H]
    [MeasurableSpace H] [BorelSpace H] (v w : H)
    {c : Ω → ℂ} {f : Ω → H} (hc : Measurable c) (hf : Measurable f) :
    Measurable (fun p ↦ f p - c p • v - w) := by
  let M (p : ℂ × H) : H := p.2 - p.1 • v
  have hM : Measurable M := measurable_uncurry_of_continuous_of_measurable
    (fun _ ↦ continuous_const.sub (continuous_id.smul continuous_const))
    (fun _ ↦ (continuous_id.sub continuous_const).measurable)
  let N (u : H) : H := u - w
  have hN : Continuous N := continuous_id.sub continuous_const
  exact hN.measurable.comp (hM.comp (hc.prodMk hf))

set_option maxHeartbeats 1450000 in
theorem measurable_localGaussianPhase_of_apply_envelope
    {Ω J : Type*} [MeasurableSpace Ω] (m : ℝ) (hm : 0 < m)
    (X : Ω → UnitTorusOperator) (D : UnitTorusOperator) (A : Ω → ℝ) (z : Ω → ℂ)
    (hA : Measurable A) (hX : ∀ p, ‖X p‖ ≤ A p) (hOp : ∀ u, Measurable (fun p ↦ X p u))
    (hz : Measurable z) (σ η g : ℝ) (s : Finset J) (f : J → UnitTorusL2) :
    Measurable (fun p ↦ localGaussianPhase m hm (X p) D σ η g s f (z p)) := by
  let V (p : Ω) := localGaussianPotential (X p) D σ η (z p)
  let E := Complex.I • ((σ : ℂ) • (1 : UnitTorusOperator))
  let a (p : Ω) := z p*(η : ℂ)
  let B (p : Ω) := A p+‖a p‖*‖D*D‖+‖E‖
  have ha : Measurable a := hz.mul_const _
  have hB : Measurable B := (hA.add (ha.norm.mul_const _)).add measurable_const
  have hNorm (p : Ω) : ‖V p‖ ≤ B p := by
    change ‖X p-a p • (D*D)-E‖ ≤ _
    have hSmul : ‖(a p : ℂ) • (D*D : UnitTorusOperator)‖ ≤ ‖a p‖ * ‖(D*D : UnitTorusOperator)‖ := by
      apply ContinuousLinearMap.opNorm_smul_le
    exact (norm_sub_le (X p-a p • (D*D)) E).trans
      (add_le_add_right ((norm_sub_le (X p) (a p • (D*D))).trans
        (add_le_add (hX p) hSmul)) ‖E‖)
  have hEval (u : UnitTorusL2) : Measurable (fun p ↦ V p u) := by
    change Measurable (fun p ↦ X p u-a p • ((D*D) u)-E u)
    exact measurable_sub_complex_smul_const (H := UnitTorusL2) ((D*D) u) (E u) ha (hOp u)
  have hR := measurable_boundedPerturbedDomainInverse_of_apply_envelope m hm V B hB hNorm hEval
  unfold localGaussianPhase
  apply Complex.continuous_exp.measurable.comp
  apply Measurable.mul_const
  apply Measurable.const_mul
  exact Finset.measurable_sum _ fun j _ ↦
    (innerSL ℂ (f j)).measurable.comp (hR.apply_continuousLinearMap (f j))

end FixedMass
