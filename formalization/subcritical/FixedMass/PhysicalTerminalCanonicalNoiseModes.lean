import FixedMass.PhysicalTerminalNoiseMode
import FixedMass.PhysicalFiniteComplexModes
import FixedMass.PhysicalCoupledPoissonCanonicalTests

/-! Each canonical linear noise direction has a finite Fourier
representation in the same real and imaginary microscopic slots. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass NNReal Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalCanonicalNoiseModes_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def canonicalTerminalNoiseMode (j : ℕ) : Grid 4 × Bool :=
  match unitTorusProbeEnumeration j with
  | Sum.inl k => k
  | Sum.inr _ => (0,false)

def canonicalTerminalNoiseWeight (j : ℕ) : ℝ :=
  match unitTorusProbeEnumeration j with
  | Sum.inl _ => 1
  | Sum.inr _ => 0

def canonicalTerminalNoiseComponent (j : ℕ) : PhysicalFourierComponent :=
  ⟨1,(canonicalTerminalNoiseMode j).2,0,(canonicalTerminalNoiseMode j).1⟩

def canonicalTerminalNoiseDirectionTest {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) : C(UnitTorus, ℝ) :=
  ∑ j : Fin n, (t j * canonicalTerminalNoiseWeight j) •
    unitTorusMicroscopicModeTest 0 (canonicalTerminalNoiseMode j).1 (canonicalTerminalNoiseMode j).2

theorem unitTorusMicroscopicModeTest_zero_toLp (k : RealTorusMode) :
    ContinuousMap.toLp (E := ℝ) 2 (volume : Measure UnitTorus) ℝ (unitTorusMicroscopicModeTest 0 k.1 k.2) =
      realTorusMode k := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (volume : Measure UnitTorus)
    (unitTorusMicroscopicModeTest 0 k.1 k.2),realTorusMode_coe k] with x hx hK
  change ((ContinuousMap.toLp (E := ℝ) 2 (volume : Measure UnitTorus) ℝ
    (unitTorusMicroscopicModeTest 0 k.1 k.2)) x) = realTorusMode k x
  rw [hx,hK]
  rcases k with ⟨j,b⟩
  cases b <;> simp [realTorusModeFn,unitTorusMicroscopicModeTest,modeComponentValue,torusOperatorModeFn,torusFourierMonomial]

theorem canonicalTerminalNoiseDirectionTest_toLp
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (m : ℝ) (hm : 0 < m) (strength : ℝ) (φ : UnitTorusMollifier)
    (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (P : Measure Ω))
    {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) :
    ContinuousMap.toLp (E := ℝ) 2 (volume : Measure UnitTorus) ℝ (canonicalTerminalNoiseDirectionTest t) =
      (unitTorusCanonicalLawData P m hm strength φ W W' hind).noiseDirection t := by
  unfold canonicalTerminalNoiseDirectionTest PhysicalLawData.noiseDirection
  simp only [map_sum,map_smul,unitTorusMicroscopicModeTest_zero_toLp]
  apply Finset.sum_congr rfl
  intro j _
  change (t j * canonicalTerminalNoiseWeight j) • realTorusMode (canonicalTerminalNoiseMode j) =
    t j • (unitTorusPhysicalProbe m hm j).noiseTest
  unfold canonicalTerminalNoiseWeight canonicalTerminalNoiseMode unitTorusPhysicalProbe
  cases unitTorusProbeEnumeration j <;> simp [noiseModeProbe,sumModeProbe]

theorem exists_lipschitzWith_canonicalTerminalNoiseDirectionTest
    {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) :
    ∃ K : ℝ≥0, LipschitzWith K (canonicalTerminalNoiseDirectionTest t) := by
  let w (j : Fin n) := t j * canonicalTerminalNoiseWeight j
  let K (j : Fin n) := torusOperatorModeLipschitzConstant (canonicalTerminalNoiseMode j).1
  let f (j : Fin n) := unitTorusMicroscopicModeTest 0 (canonicalTerminalNoiseMode j).1 (canonicalTerminalNoiseMode j).2
  have hK (j : Fin n) : LipschitzWith (K j) (f j) := by
    simpa only [sub_zero] using lipschitzWith_unitTorusMicroscopicModeTest 0
      (canonicalTerminalNoiseMode j).1 (canonicalTerminalNoiseMode j).2
  refine ⟨∑ j : Fin n, (|w j|).toNNReal*K j,LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simp only [canonicalTerminalNoiseDirectionTest,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  change dist (∑ j, w j*f j x) (∑ j, w j*f j y) ≤ ((∑ j : Fin n, (|w j|).toNNReal*K j : ℝ≥0) : ℝ)*dist x y
  rw [Real.dist_eq,← Finset.sum_sub_distrib,NNReal.coe_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [← mul_sub,abs_mul,NNReal.coe_mul,Real.coe_toNNReal _ (abs_nonneg _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [← Real.dist_eq]; exact (hK j).dist_le_mul x y) (abs_nonneg _)

theorem integral_canonicalTerminalNoiseDirectionTest_eq_modeObservation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε : ℝ) {g : ℝ} (hg : g ≠ 0) {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    (∫ x, canonicalTerminalNoiseDirectionTest t x * (φ.sample W ε ω x).re) =
      ∑ j : Fin n, (t j*canonicalTerminalNoiseWeight j) *
        modeComponentValue (canonicalTerminalNoiseMode j).2 ((g : ℂ)⁻¹ *
          torusOperatorKernelCoeff (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) 0 (canonicalTerminalNoiseMode j).1) := by
  let f (j : Fin n) := unitTorusMicroscopicModeTest 0 (canonicalTerminalNoiseMode j).1 (canonicalTerminalNoiseMode j).2
  let w (j : Fin n) := t j * canonicalTerminalNoiseWeight j
  let y (x : UnitTorus) := (φ.sample W ε ω x).re
  have hy : Continuous y := Complex.continuous_re.comp (φ.sample W ε ω).continuous
  have hEq : (fun x ↦ canonicalTerminalNoiseDirectionTest t x * y x) = fun x ↦ ∑ j, (w j*f j x)*y x := by
    funext x
    simp only [canonicalTerminalNoiseDirectionTest,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,← Finset.sum_mul,f,w]
  change (∫ x, canonicalTerminalNoiseDirectionTest t x*y x) = _
  rw [hEq,integral_finset_sum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_assoc,integral_const_mul]
    rw [normalized_microscopicModeComponent_eq_integral φ W ε hg]
    simp only [w,f,y,mul_assoc]
  · intro j _
    exact ((continuous_const.mul (f j).continuous).mul hy).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end
end FixedMass
