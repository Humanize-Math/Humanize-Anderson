import FixedMass.PhysicalInitialComparablePointDecomposition

/-! The two centered microscopic multiplier parts have zero mean.
The initial deterministic constant and the quadratic correction give
the mean at a comparable observation radius. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem integral_initialTruncationHeatPoint_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {A c ε t : ℝ} (hA : 0 < A) (hc : 0 < c) (hε : 0 < ε) (ht : 0 < t)
    (hClear : ε*(2*(φ.radius+3)) < 1) (strength R : ℝ) (x y : UnitTorus) :
    (∫ ω, R^6*(∫ u : UnitTorus, compactTorusHeat4 1 t (x-u)*compactTorusHeat4 1 t (y-u)*
      physicalInitialTruncationError φ W A strength ε ω u) ∂P) = 0 := by
  obtain ⟨D,hD,hMom⟩ := φ.exists_integral_physicalInitialTruncationError_pow_le hA hc
  let r := c*ε
  let hr : 0 < r := mul_pos hc hε
  let w (u : UnitTorus) := compactTorusHeat4 1 t (x-u)*compactTorusHeat4 1 t (y-u)
  let T (ω : Ω) (u : UnitTorus) := physicalInitialTruncationError φ W A strength ε ω u
  let X (ω : Ω) (u : UnitTorus) := w u*(r^2*T ω u)
  have hw : Continuous w := ((uvCompactTorusHeat4_continuous ht).comp (continuous_const.sub continuous_id)).mul
    ((uvCompactTorusHeat4_continuous ht).comp (continuous_const.sub continuous_id))
  have hX : Measurable (uncurry X) := (hw.measurable.comp measurable_snd).mul
    ((measurable_physicalInitialTruncationError φ W A strength ε).const_mul (r^2))
  let B := ‖(⟨w,hw⟩ : C(UnitTorus,ℝ))‖
  have hB : 0 ≤ B := norm_nonneg _
  have hW (u : UnitTorus) : |w u| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact (⟨w,hw⟩ : C(UnitTorus,ℝ)).norm_coe_le_norm u
  have hInt : Integrable (uncurry X) (P.prod (volume : Measure UnitTorus)) := by
    have h := integrable_prod_abs_pow_of_uniform_moments P (volume : Measure UnitTorus) X hX
      (B := B*D*(coupling strength ε)^2) (by positivity) (n := 1) ?_
    · have h' : Integrable (fun p : Ω × UnitTorus ↦ ‖X p.1 p.2‖) (P.prod volume) := by
        simpa only [pow_one,Real.norm_eq_abs] using h
      exact (integrable_norm_iff hX.aestronglyMeasurable).mp h'
    · intro u
      obtain ⟨hI,hLe⟩ := hMom W hε hClear u 1
      have hEq (ω : Ω) : |X ω u| = |w u| * |r^2*T ω u| := abs_mul _ _
      simp only [pow_one,Nat.cast_one,mul_one] at hI hLe ⊢
      simp_rw [hEq]
      refine ⟨hI.const_mul _,?_⟩
      rw [integral_const_mul]
      exact (mul_le_mul (hW u) hLe (integral_nonneg (fun _ ↦ abs_nonneg _)) hB).trans_eq (by ring)
  have hX₀ (u : UnitTorus) : (∫ ω, X ω u ∂P) = 0 := by
    change (∫ ω, w u*(r^2*T ω u) ∂P) = _
    rw [integral_const_mul,integral_const_mul,integral_physicalInitialTruncationError_zero φ W hA.le strength hε u,
      mul_zero,mul_zero]
  have hMean : (∫ ω, ∫ u, X ω u ∂(volume : Measure UnitTorus) ∂P) = 0 := by
    rw [integral_integral_swap hInt]
    simp only [hX₀,integral_zero]
  have hEq (ω : Ω) :
      (∫ u : UnitTorus, X ω u) = r^2*(∫ u : UnitTorus, w u*T ω u) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun u ↦ by dsimp only [X]; ring
  have hZ (ω : Ω) : (∫ u : UnitTorus, w u*T ω u) = (r^2)⁻¹*(∫ u : UnitTorus, X ω u) := by
    rw [hEq,← mul_assoc,inv_mul_cancel₀ (sq_pos_of_pos hr).ne',one_mul]
  change (∫ ω, R^6*(∫ u : UnitTorus, w u*T ω u) ∂P) = _
  simp_rw [hZ]
  rw [integral_const_mul,integral_const_mul,hMean,mul_zero,mul_zero]

set_option maxHeartbeats 2400000 in
theorem UnitTorusMollifier.exists_abs_initialComparablePoint_mean_le
    (φ : UnitTorusMollifier) {m δ α c A strength S : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c) (hA : 0 < A)
    (hstrength : 0 < strength) (hS : 0 ≤ S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε counterterm R : ℝ}
      (hε : 0 < ε) (hε₁ : ε < 1),
      ε*(2*(φ.radius+3)) < 1 → A*c^2 ≤ 1/8 → |counterterm| * (c*ε)^2 ≤ 1/8 →
      c*ε ≤ 1 → 2*Real.pi*(c*ε) ≤ 1 → 2*(α*R^2) ≤ 1 → 2*(α*(c*ε)^2) ≤ 1 →
      |counterterm| * (c*ε)^2 ≤ S*coupling strength ε^2 →
      coupling strength ε ≤ 1 → ∀ (hR : 0 < R), c*ε ≤ R → R ≤ 2*(c*ε) →
      ∀ x y : UnitTorus,
        let r := c*ε
        let hr := mul_pos hc hε
        let hθ := mul_pos hα (sq_pos_of_pos hR)
        let U := clampedScreeningInitial hA.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
        let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
        let Y (ω : Ω) := R^6*(physicalHeatSmoothedKernel hθ (effectivePotential K (U.operator ω)) (x,y)).re
        (∀ᵐ ω ∂P, physicalScreeningGapAt m hm hr δ (U.operator ω)) →
        |∫ ω, Y ω ∂P| ≤ B/logCutoff ε := by
  obtain ⟨_,C,_,hC,hQuad⟩ := φ.exists_initialComparableQuadraticPoint_mean_and_tail_le hm hδ hδsmall hα hc
    (show (0:ℝ) < 1 from zero_lt_one) hstrength hS
  obtain ⟨D,hD,hHeat⟩ := periodHeat4Real_uniform
  let B := C+(2*D/(2*α)^2)*(4*S*strength^2)
  refine ⟨B,by dsimp only [B]; positivity,?_⟩
  intro Ω _ P _ W ε counterterm R hε hε₁ hClear hSize hTerm hr₁ hπ hTime ht0 hTerm' hg hR hrR hR' x y
    r hr hθ U K Y hGap
  let L := logCutoff ε
  have hL : 0 < L := logCutoff_pos hε hε₁
  let z := (Real.sqrt L)⁻¹
  have hz : 0 < z := inv_pos.mpr (Real.sqrt_pos.mpr hL)
  have hzL : 1 ≤ L*z^2 := by dsimp only [z]; rw [inv_pow,Real.sq_sqrt hL.le,mul_inv_cancel₀ hL.ne']
  have hCut : α*r^2 ≤ α*R^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrR 2) hα.le
  let ψ := diagonalTensorTest (fun _ : Fin 1 ↦ R^6)
    (fun _ ↦ unitTorusRealHeatBump hθ x) (fun _ ↦ unitTorusRealHeatBump hθ y)
  let G := microscopicGaussianPairing φ W ε (coupling strength ε) ψ
  let T (ω : Ω) := R^6*∫ u : UnitTorus, compactTorusHeat4 1 (α*R^2) (x-u)*
    compactTorusHeat4 1 (α*R^2) (y-u)*physicalInitialTruncationError φ W A strength ε ω u
  let Q (ω : Ω) := R^6*(physicalHeatSmoothedKernel hθ
    (effectivePotential K (U.operator ω)-U.operator ω) (x,y)).re
  obtain ⟨hIT,hIQ,hY,_⟩ := physicalInitialPoint_decomposition hm hr hR hδ hα hA.le hθ hCut
    φ W strength hε counterterm x y hGap
  have hQ : (∫ ω, |Q ω| ∂P) ≤ C/L :=
    (hQuad W hA.le hε hε₁ hClear hSize hTerm hr₁ hπ ht0 hTerm' hg hR hR' hCut hz hzL x y).2.1
  obtain ⟨hIG,hMG⟩ := integrable_microscopicGaussianPairing_and_mean_zero φ W hε (coupling strength ε) ψ
  have hMT : (∫ ω, T ω ∂P) = 0 :=
    integral_initialTruncationHeatPoint_zero φ W hA hc hε hθ hClear strength R x y
  let d := counterterm*(∫ u, ψ u)
  have hMean : (∫ ω, Y ω ∂P) = (∫ ω, Q ω ∂P)-d := by
    have hY' : Y = fun p ↦ G p+T p+Q p-d := funext hY
    change Integrable G P at hIG
    change Integrable T P at hIT
    change Integrable Q P at hIQ
    have hGT : Integrable (fun p ↦ G p+T p) P := hIG.add hIT
    have hGTQ : Integrable (fun p ↦ G p+T p+Q p) P := hGT.add hIQ
    rw [hY',integral_sub hGTQ (integrable_const d)]
    rw [integral_add hGT hIQ,integral_add hIG hIT,hMG,hMT,zero_add,zero_add,
      integral_const,measureReal_univ_eq_one,one_smul]
  have hDiag : (∫ u, ψ u) = R^6*compactTorusHeat4 1 (α*R^2+α*R^2) (x-y) := by
    calc
      _ = ∫ u : UnitTorus, R^6*(compactTorusHeat4 1 (α*R^2) (x-u)*
          compactTorusHeat4 1 (α*R^2) (u-y)) := by
        apply integral_congr_ae
        exact ae_of_all _ fun u ↦ by
          simp only [ψ,diagonalTensorTest_apply,physicalCoarseTensorTest,ContinuousMap.coe_mk,Fin.sum_univ_one]
          change R^6*compactTorusHeat4 1 (α*R^2) (x-u)*compactTorusHeat4 1 (α*R^2) (y-u) = _
          rw [show y-u = -(u-y) by abel,compactTorusHeat4_even,mul_assoc]
      _ = _ := by rw [integral_const_mul,compactTorusHeat4_semigroup 1 hθ hθ]
  let v := α*R^2+α*R^2
  have hv : 0 < v := add_pos hθ hθ
  have hv₁ : v ≤ 1 := by dsimp only [v]; linarith only [hTime]
  have hHeat' : compactTorusHeat4 1 v (x-y) ≤ 2*D/v^2 := by
    have h := hHeat (L := 1) zero_lt_one hv (torusRepresentative4 1 (x-y))
    rw [← compactTorusHeat4_projection,torusProjection4_representative] at h
    simp only [inv_one,one_pow] at h
    have hV : 1 ≤ v⁻¹^2 := one_le_pow₀ ((one_le_inv₀ hv).2 hv₁)
    refine (h.trans (mul_le_mul_of_nonneg_left (add_le_add_left hV _) hD)).trans_eq ?_
    rw [inv_pow]
    ring
  have hVeq : R^6*(2*D/v^2) = (2*D/(2*α)^2)*R^2 := by
    dsimp only [v]
    field_simp [hα.ne',hR.ne']
    ring
  have hStrength : coupling strength ε^2 = strength^2/L := by
    change (strength/Real.sqrt L)^2 = _
    rw [div_pow,Real.sq_sqrt hL.le]
  have hTerm'' : |counterterm| * R^2 ≤ 4*S*strength^2/L := by
    have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hR' 2) (abs_nonneg counterterm)
    have h₀ : |counterterm| * (2*(c*ε))^2 = 4*(|counterterm| * (c*ε)^2) := by ring
    exact (ht.trans_eq h₀).trans ((mul_le_mul_of_nonneg_left hTerm' (by norm_num)).trans_eq (by rw [hStrength]; ring))
  have hd : |d| ≤ (2*D/(2*α)^2)*(4*S*strength^2/L) := by
    dsimp only [d]
    rw [hDiag]
    have hvHeat : 0 ≤ compactTorusHeat4 1 v (x-y) := periodHeat4Real_nonneg _ _ _
    change |counterterm*(R^6*compactTorusHeat4 1 v (x-y))| ≤ _
    rw [abs_mul,abs_of_nonneg (mul_nonneg (by positivity) hvHeat)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHeat' (by positivity)) (abs_nonneg _)).trans ?_
    rw [hVeq,← mul_left_comm]
    exact mul_le_mul_of_nonneg_left hTerm'' (by positivity)
  rw [hMean]
  exact (abs_sub _ _).trans ((add_le_add (abs_integral_le_integral_abs.trans hQ) hd).trans_eq
    (by dsimp only [B]; ring))

end FixedMass
