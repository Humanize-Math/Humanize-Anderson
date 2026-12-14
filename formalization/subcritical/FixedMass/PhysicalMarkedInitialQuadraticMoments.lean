import FixedMass.PhysicalMarkedInitialQuadratic
import FixedMass.PhysicalInitialLocalEnvelope
import FixedMass.GaussianEnvelopeMoments

/-! Fixed-order moments of the actual initial marked quadratic
remainder, with its spatial decay. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem UnitTorusMollifier.exists_eLpNorm_initialMarkedQuadratic_le (φ : UnitTorusMollifier)
    {m δ α c : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {B ε strength counterterm : ℝ}
      (hB : 0 ≤ B) (hε : 0 < ε), 0 < strength → ε < 1 → ε*(2*(φ.radius+3)) < 1 →
      B*c^2 ≤ 1/8 → |counterterm| * (c*ε)^2 ≤ 1/8 →
      c*ε ≤ 1 → 2*Real.pi*(c*ε) ≤ 1 → 2*((1+α)*(c*ε)^2) ≤ 1 →
      ∀ (x y : UnitTorus) (p : ℕ), 0 < p →
      let r := c*ε
      let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let K := cutoffGreen m (r^2) hm (pow_pos (mul_pos hc hε) 2)
      let ht := mul_pos hα (sq_pos_of_pos (mul_pos hc hε))
      let Q (ω : Ω) := physicalHeatSmoothedKernel ht
        (effectiveMarked K (U.operator ω)-1-U.operator ω*K-K*U.operator ω) (x,y)
      eLpNorm Q p P ≤ ENNReal.ofReal (C*r⁻¹^4*(coupling strength ε+r^2*|counterterm|)^2*
        p*Real.exp (-γ*(dist x y/r))) := by
  obtain ⟨A,γ,hA,hγ,hQ⟩ := exists_smoothedMarked_sub_identity_sub_linear_le_of_two_local_bounds hm
    (show 0 < 3*δ by positivity) hα
  obtain ⟨B,C,hB,hC,hTail⟩ := φ.exists_clampedInitialLocalEnvelope_tail hγ hc
  let D := 1+A*B^2
  let E := 1+2*C
  have hD : 0 < D := by dsimp only [D]; positivity
  have hE : 1 ≤ E := le_add_of_nonneg_right (by positivity)
  let F := (1+E*Real.exp 1)^2*D*2
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  refine ⟨F,γ,hF,hγ,?_⟩
  intro Ω _ P _ W Bclamp ε strength counterterm hCl hε hStrength hε₁ hClear hSize hTerm hr₁ hπ hTime x y p hp r U K ht Q
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  have hr : 0 < r := mul_pos hc hε
  let β := coupling strength ε+r^2*|counterterm|
  have hg : 0 < coupling strength ε := div_pos hStrength (Real.sqrt_pos.mpr (logCutoff_pos hε hε₁))
  have hβ : 0 < β := add_pos_of_pos_of_nonneg hg (by positivity)
  let z := γ*(dist x y/r)
  let N := Real.sqrt D*r⁻¹^2*β*Real.exp (-(z/2))
  have hN : 0 < N := by dsimp only [N]; positivity
  have hN₂ : N^2 = D*r⁻¹^4*β^2*Real.exp (-z) := by
    simp only [N,mul_pow,Real.sq_sqrt hD.le,← pow_mul]
    rw [pow_two (Real.exp (-(z/2))),← Real.exp_add,show -(z/2)+ -(z/2) = -z by ring]
  have hGap (ω : Ω) : physicalScreeningGapAt m hm hr (3*δ) (U.operator ω) := by
    rw [show U.operator ω = initialEffectivePotential Bclamp strength ε counterterm (φ.sample W ε ω) from
      clampedScreeningInitial_operator_eq hCl strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε) ω]
    exact physicalScreeningGapAt_of_initial_clamp hm hCl hε hc hδsmall hSize hTerm (φ.sample W ε ω)
  have hQm : Measurable Q := by
    let a := physicalHeatVector ht x
    let b := physicalHeatVector ht y
    have hJ := (U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) b).snd.fst
    have hU₀ := U.operator_measurable (K b)
    have hU₁ := K.measurable.comp (U.operator_measurable b)
    exact (innerSL ℂ a).measurable.comp (((hJ.sub measurable_const).sub hU₀).sub hU₁)
  have hP (u : ℝ) (hu : 1 ≤ u) : P {ω | N^2*u^2 < ‖Q ω‖} ≤ ENNReal.ofReal (E*Real.exp (-(u^2))) := by
    let Bad (a : UnitTorus) := {ω | ∃ d,B*β*u*Real.exp (γ*(dist d a/r)) < r^2*|U.value (ω,d)|}
    have hBad (a : UnitTorus) : P (Bad a) ≤ ENNReal.ofReal (C*Real.exp (-(u^2))) :=
      hTail W hCl hε hStrength.le hClear a hu
    let b := B*β*u/r^2
    have hb : 0 ≤ b := by dsimp only [b]; positivity
    have hLocal (a : UnitTorus) (ω : Ω) (hGood : ω ∉ Bad a) (d : UnitTorus) :
        |U.value (ω,d)| ≤ b*Real.exp (γ*(dist d a/r)) := by
      have h : r^2*|U.value (ω,d)| ≤ B*β*u*Real.exp (γ*(dist d a/r)) := le_of_not_gt (fun h => hGood ⟨d,h⟩)
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
      exact h.trans_eq (by dsimp only [b]; field_simp [hr.ne'] <;> ring)
    have hGood (ω : Ω) (hx : ω ∉ Bad x) (hy : ω ∉ Bad y) : ‖Q ω‖ ≤ N^2*u^2 := by
      have h := hQ hr hr₁ hπ hTime U ω (hGap ω) x y hb hb (hLocal x ω hx) (hLocal y ω hy)
      have hbScale : r^2*b = B*β*u := by dsimp only [b]; field_simp [hr.ne']
      rw [hbScale] at h
      change r^4*‖Q ω‖ ≤ _ at h
      apply le_of_mul_le_mul_left _ (pow_pos hr 4)
      rw [hN₂]
      have hS : A*B^2 ≤ D := le_add_of_nonneg_left zero_le_one
      calc
        _ ≤ A*(B*β*u)*(B*β*u)*Real.exp (-z) := by simpa only [z,neg_mul] using h
        _ = (A*B^2)*(β^2*u^2*Real.exp (-z)) := by ring
        _ ≤ D*(β^2*u^2*Real.exp (-z)) := mul_le_mul_of_nonneg_right hS (by positivity)
        _ = _ := by field_simp [hr.ne'] <;> ring
    have hCover : {ω | N^2*u^2 < ‖Q ω‖} ⊆ Bad x ∪ Bad y := by
      intro ω hω
      by_cases hw : ω ∈ Bad x ∪ Bad y
      · exact hw
      · exact False.elim ((not_lt.mpr (hGood ω (fun h => hw (Or.inl h)) (fun h => hw (Or.inr h)))) hω)
    refine (measure_mono hCover).trans ((measure_union_le _ _).trans ((add_le_add (hBad x) (hBad y)).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [E]
    nlinarith only [Real.exp_nonneg (-(u^2))]
  refine (eLpNorm_le_of_square_envelope_tail P hQm hN hE hP hp).trans_eq ?_
  rw [hN₂]
  congr 1
  dsimp only [F,z,β]
  ring

end FixedMass
