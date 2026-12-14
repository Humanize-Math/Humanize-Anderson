import FixedMass.QuadraticTightnessNativeProbes
import FixedMass.QuadraticTightnessTerminalAssembly

/-! The canonical finite-dimensional tests satisfy the actual
regularity requirements of the mixed Poisson comparison. -/

open Function MeasureTheory PAM4D ProbabilityTheory
open scoped BigOperators ComplexConjugate ContinuousMap FixedMass InnerProductSpace

namespace FixedMass
noncomputable section

local instance physicalCoupledPoissonCanonicalTests_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem unitTorusCanonicalLawData_noiseDirection_bounded
    {Ω : Type*} [MeasurableSpace Ω] (p : ProbabilityMeasure Ω)
    (m : ℝ) (hm : 0 < m) (strength : ℝ) (φ : UnitTorusMollifier)
    (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (p : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (p : Measure Ω))
    {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) :
    ∃ B ≥ 0, ∀ᵐ x ∂(volume : Measure UnitTorus),
      |(unitTorusCanonicalLawData p m hm strength φ W W' hind).noiseDirection t x| ≤ B := by
  let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
  choose F hSmooth hF using fun i : Fin n ↦ unitTorusPhysicalProbe_native_noiseTest m hm i.val
  let G : C(UnitTorus, ℝ) := ∑ i : Fin n, t i • F i
  have hG : ContinuousMap.toLp (E := ℝ) 2 (volume : Measure UnitTorus) ℝ G = M.noiseDirection t := by
    unfold G PhysicalLawData.noiseDirection
    simp only [map_sum,map_smul,hF]
    rfl
  refine ⟨‖G‖,norm_nonneg _,?_⟩
  rw [← hG]
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (volume : Measure UnitTorus) G] with x hx
  change |(ContinuousMap.toLp (E := ℝ) 2 (volume : Measure UnitTorus) ℝ G) x| ≤ ‖G‖
  rw [hx,← Real.norm_eq_abs]
  exact ContinuousMap.norm_coe_le_norm G x

theorem unitTorusPhysicalProbe_test_conjugation_eq (m : ℝ) (hm : 0 < m) (i : ℕ) :
    unitTorusL2Conjugation (unitTorusPhysicalProbe m hm i).test = (unitTorusPhysicalProbe m hm i).test := by
  obtain ⟨F,_,hF,hEq⟩ := unitTorusPhysicalProbe_native_test m hm i
  rw [← hEq]
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (torusInitialDataL2 F),
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus) F] with x hx hFx
  change unitTorusL2Conjugation (torusInitialDataL2 F) x = torusInitialDataL2 F x
  rw [hx,show torusInitialDataL2 F x = F x from hFx]
  exact Complex.conj_eq_iff_im.mpr (hF x)

theorem unitTorusRapidPhysicalProbe_test_conjugation_eq (m : ℝ) (hm : 0 < m)
    (f : UnitTorusRapidCoefficientSpace) :
    unitTorusL2Conjugation (unitTorusRapidPhysicalProbe m hm f).test = (unitTorusRapidPhysicalProbe m hm f).test := by
  let F := unitTorusRapidPhysicalProbe m hm f
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe F.test,F.real_test] with x hx hFx
  exact hx.trans (Complex.conj_eq_iff_im.mpr hFx)

theorem weightedTerminalTest_conjugation_eq
    {Ω : Type*} [MeasurableSpace Ω] {p : ProbabilityMeasure Ω}
    {m strength : ℝ} (hm : 0 < m) (φ : UnitTorusMollifier)
    (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (p : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (p : Measure Ω))
    {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    unitTorusL2Conjugation (weightedTerminalTest (strength := strength) hm φ W W' hind t i) =
      weightedTerminalTest (strength := strength) hm φ W W' hind t i := by
  simp only [weightedTerminalTest,unitTorusL2Conjugation_smul,Complex.conj_ofReal]
  rw [show (unitTorusCanonicalLawData p m hm strength φ W W' hind).probe i = unitTorusPhysicalProbe m hm i from rfl]
  rw [unitTorusPhysicalProbe_test_conjugation_eq]

theorem fixedMassResolventPhase_absorb_nonneg_weights {J : Type*}
    (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ) (z : ℂ) (g : ℝ)
    (s : Finset J) (w : J → ℝ) (f : J → UnitTorusL2) (hw : ∀ i ∈ s, 0 ≤ w i)
    (p : C(UnitTorus, ℂ) × ℝ) :
    fixedMassResolventPhase m hm strength ε counterterm z g s w f p =
      fixedMassResolventPhase m hm strength ε counterterm z g s (fun _ ↦ 1)
        (fun i ↦ (Real.sqrt (w i) : ℂ) • f i) p := by
  unfold fixedMassResolventPhase
  congr 4
  apply Finset.sum_congr rfl
  intro i hi
  simp only [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,Complex.ofReal_one,one_mul,
    ← Complex.ofReal_mul,Real.mul_self_sqrt (hw i hi)]

theorem fixedMassResolventPhase_add_offset {J : Type*}
    (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ) (z : ℂ) (g : ℝ)
    (s : Finset J) (w : J → ℝ) (f : J → UnitTorusL2) (p : C(UnitTorus, ℂ) × ℝ) (d : ℝ) :
    fixedMassResolventPhase m hm strength ε counterterm z g s w f (p.1,p.2+d) =
      Complex.exp ((d : ℂ)*Complex.I)*fixedMassResolventPhase m hm strength ε counterterm z g s w f p := by
  unfold fixedMassResolventPhase
  simp only [Complex.ofReal_add,add_mul,← add_assoc,Complex.exp_add]
  ac_rfl

theorem norm_det_realPhase_mul_sub_eq (d : ℝ) (x y : ℂ) :
    ‖Complex.exp ((d : ℂ)*Complex.I)*x - Complex.exp ((d : ℂ)*Complex.I)*y‖ = ‖x-y‖ := by
  rw [← mul_sub,norm_mul,Complex.norm_exp]
  simp [Complex.mul_re]

end
end FixedMass
