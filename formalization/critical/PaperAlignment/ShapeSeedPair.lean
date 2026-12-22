import Critical.PairPrefixSeed
import PaperAlignment.ShapeSegment

open Filter Function MeasureTheory PAM4D Set
open scoped ContinuousMap FixedMass InnerProductSpace

noncomputable section
namespace FixedMass
open Critical.TwoLoop.Return.FinitePart

local instance segDecayFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem seg_realTorusL2_inner_eq_zero_of_disjoint_support {E F : Set UnitTorus}
    (hEF : Disjoint E F) (a b : RealTorusL2)
    (ha : ∀ᵐ z ∂(volume : Measure UnitTorus), z ∉ E → a z = 0)
    (hb : ∀ᵐ z ∂(volume : Measure UnitTorus), z ∉ F → b z = 0) : ⟪a,b⟫_ℝ = 0 := by
  rw [MeasureTheory.L2.inner_def,← integral_zero]
  apply integral_congr_ae
  filter_upwards [ha,hb] with z hza hzb
  by_cases hz : z ∈ E
  · rw [hzb (fun hf ↦ Set.disjoint_left.mp hEF hz hf),inner_zero_right]
  · rw [hza hz,inner_zero_left]

private theorem seg_exp_neg_sq_div_le_exp_shift {a x : ℝ} (ha : 0 < a) :
    Real.exp (-(x^2)/a) ≤ Real.exp (a/4)*Real.exp (-x) := by
  rw [← Real.exp_add,Real.exp_le_exp,div_le_iff₀ ha]
  nlinarith only [sq_nonneg (x-a/2)]

set_option maxHeartbeats 3300000 in
theorem segment_heatNoiseTest_inner_exp_bounds
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : UnitTorusMollifier) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ), τ ≤ 1 →
      ε*φ.radius ≤ H*Real.sqrt τ → ∀ (x y : Fin 2 → UnitTorus),
      let f (i : Fin 2) : RealTorusL2 := ∫ z, unitHeatNoiseTest hτ (x i) (y i) z • φ.test hε z
      ‖⟪f 0,f 1⟫_ℝ‖ ≤ C*τ⁻¹^6*Real.exp (-(dist (x 0) (x 1)/Real.sqrt τ)) ∧
      ∀ i, ‖⟪f 0,f 1⟫_ℝ‖ ≤ C*τ⁻¹^6*Real.exp (-(dist (x i) (y i)/Real.sqrt τ)) := by
  obtain ⟨A,hA,hHeat⟩ := exists_unitTorusHeat_gaussian_bound
  let K := 8*(1+H)
  let C := (3*A^3)*(Real.exp K+Real.exp 64+Real.exp 8)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro φ ε τ hε hτ hτ₁ hReach x y f
  let R := Real.sqrt (A^3)*τ⁻¹^3
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hRsq : R^2 = A^3*τ⁻¹^6 := by
    dsimp only [R]
    rw [mul_pow,Real.sq_sqrt (pow_nonneg hA _)]
    ring
  have hCoeff {j a : ℝ} (hj : 0 ≤ j) (hj' : j ≤ 3) (ha : Real.exp a ≤ Real.exp K+Real.exp 64+Real.exp 8) :
      (j*R^2)*Real.exp a ≤ C*τ⁻¹^6 := by
    rw [hRsq,show j*(A^3*τ⁻¹^6)*Real.exp a = (j*A^3*Real.exp a)*τ⁻¹^6 by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right hj' (pow_nonneg hA _)) ha (Real.exp_nonneg _) (by positivity))
      (pow_nonneg (inv_nonneg.mpr hτ.le) _)
  have hTest (i : Fin 2) : ‖f i‖ ≤ R*Real.exp (-(dist (x i) (y i)^2)/(32*τ)) :=
    (φ.norm_integral_smul_test_le hε _).trans
      (unitHeatNoiseTest_toLp_norm_le hA hτ (hHeat hτ hτ₁) (x i) (y i))
  have hFull (i : Fin 2) : ‖f i‖ ≤ R := (hTest i).trans (mul_le_of_le_one_right hR
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
  let d (i : Fin 2) := dist (x i) (y i)/Real.sqrt τ
  let e := dist (x 0) (x 1)/Real.sqrt τ
  have hLin (i : Fin 2) : ‖f i‖ ≤ (R*Real.exp 8)*Real.exp (-d i) := by
    have hExp : -(dist (x i) (y i)^2)/(32*τ) = -((d i)^2)/32 := by
      dsimp only [d]
      rw [div_pow,Real.sq_sqrt hτ.le]
      ring
    exact ((hTest i).trans_eq (congrArg (fun q ↦ R*Real.exp q) hExp)).trans
      ((mul_le_mul_of_nonneg_left (seg_exp_neg_sq_div_le_exp_shift (a := 32) (x := d i) (by norm_num)) hR).trans_eq
        (by norm_num; ring))
  have hInner := norm_inner_le_norm (𝕜 := ℝ) (f 0) (f 1)
  constructor
  · by_cases h : e ≤ K
    · have hExp : 1 ≤ Real.exp K*Real.exp (-e) := by
        rw [← Real.exp_add,← Real.exp_zero,Real.exp_le_exp]
        linarith
      have h := hCoeff (j := 1) (a := K) (by norm_num) (by norm_num)
        (by linarith only [Real.exp_nonneg 64,Real.exp_nonneg 8])
      calc
        ‖⟪f 0,f 1⟫_ℝ‖ ≤ R*R := hInner.trans (mul_le_mul (hFull 0) (hFull 1) (norm_nonneg _) hR)
        _ ≤ R^2*(Real.exp K*Real.exp (-e)) := (by ring : R*R = R^2*1).le.trans
          (mul_le_mul_of_nonneg_left hExp (sq_nonneg R))
        _ ≤ _ := by
          rw [← mul_assoc,← one_mul (R^2)]
          exact mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
    · have he : K < e := lt_of_not_ge h
      let N := e/4
      have hN : 0 ≤ N := div_nonneg (div_nonneg dist_nonneg hs.le) (by norm_num)
      let p (i : Fin 2) : RealTorusL2 := ∫ z, unitLocalizedHeatNoiseTest hτ (x i) (y i) N z • φ.test hε z
      let σ := (N+1)*Real.sqrt τ+ε*φ.radius
      have hStep : 8*(Real.sqrt τ+ε*φ.radius) < dist (x 0) (x 1) := by
        have hh := (lt_div_iff₀ hs).mp he
        dsimp only [K] at hh
        nlinarith only [hh,hReach]
      have hNs : N*Real.sqrt τ = dist (x 0) (x 1)/4 := by
        dsimp only [N,e]
        field_simp [hs.ne']
        <;> ring
      have hDis : Disjoint (Metric.closedBall (x 0) σ) (Metric.closedBall (x 1) σ) := by
        apply Metric.closedBall_disjoint_closedBall
        dsimp only [σ]
        rw [add_mul,one_mul,hNs]
        linarith only [hStep,show 0 ≤ dist (x 0) (x 1) from dist_nonneg]
      have hSupport (i : Fin 2) : ∀ᵐ z ∂(volume : Measure UnitTorus),
          z ∉ Metric.closedBall (x i) σ → p i z = 0 :=
        ae_localizedHeatNoiseTest_zero_outside_enlargedBall φ hε hτ (x i) (y i) N
      have hZero : ⟪p 0,p 1⟫_ℝ = 0 :=
        seg_realTorusL2_inner_eq_zero_of_disjoint_support hDis (p 0) (p 1) (hSupport 0) (hSupport 1)
      have hErr (i : Fin 2) : ‖f i-p i‖ ≤ R*Real.exp (-(N^2)/16) := by
        let u := unitHeatNoiseTest hτ (x i) (y i)
        let v := unitLocalizedHeatNoiseTest hτ (x i) (y i) N
        have hU : Integrable (fun z ↦ u z • φ.test hε z) :=
          (u.continuous.smul (φ.continuous_test hε)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hV : Integrable (fun z ↦ v z • φ.test hε z) :=
          (v.continuous.smul (φ.continuous_test hε)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hEq : f i-p i = ∫ z, (u-v) z • φ.test hε z := by
          simpa only [ContinuousMap.sub_apply,sub_smul,Pi.sub_apply] using (integral_sub hU hV).symm
        rw [hEq]
        have hDiff := φ.norm_integral_smul_test_le hε (u-v)
        have hLoc := unitHeatNoiseTest_sub_localized_toLp_norm_le hA hτ (hHeat hτ hτ₁) (x i) (y i) hN
        exact hDiff.trans hLoc
      have hP (i : Fin 2) : ‖p i‖ ≤ 2*R := by
        have hErr' := (hErr i).trans (mul_le_of_le_one_right hR
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))))
        calc
          ‖p i‖ = ‖(p i-f i)+f i‖ := by rw [sub_add_cancel]
          _ ≤ ‖p i-f i‖+‖f i‖ := norm_add_le _ _
          _ ≤ 2*R := by rw [norm_sub_rev (p i) (f i)]; linarith only [hErr',hFull i]
      have hSplit : ⟪f 0,f 1⟫_ℝ = ⟪f 0-p 0,f 1⟫_ℝ+⟪p 0,f 1-p 1⟫_ℝ := by
        rw [inner_sub_left,inner_sub_right,hZero,sub_zero,sub_add_cancel]
      have hNexp : -(N^2)/16 = -(e^2)/256 := by dsimp only [N]; ring
      have hExp := seg_exp_neg_sq_div_le_exp_shift (a := 256) (x := e) (by norm_num)
      have h := hCoeff (j := 3) (a := 64) (by norm_num) le_rfl
        (by linarith only [Real.exp_nonneg K,Real.exp_nonneg 8])
      have h₀ := (norm_inner_le_norm (𝕜 := ℝ) (f 0-p 0) (f 1)).trans
        (mul_le_mul (hErr 0) (hFull 1) (norm_nonneg _) (by positivity : 0 ≤ R*Real.exp (-(N^2)/16)))
      have h₁ := (norm_inner_le_norm (𝕜 := ℝ) (p 0) (f 1-p 1)).trans
        (mul_le_mul (hP 0) (hErr 1) (norm_nonneg _) (by positivity : 0 ≤ 2*R))
      rw [hSplit]
      refine (norm_add_le _ _).trans ((add_le_add h₀ h₁).trans ?_)
      rw [show R*Real.exp (-(N^2)/16)*R+2*R*(R*Real.exp (-(N^2)/16)) =
        (3*R^2)*Real.exp (-(N^2)/16) by ring,hNexp]
      refine (mul_le_mul_of_nonneg_left hExp (by positivity)).trans ?_
      rw [← mul_assoc,show (256:ℝ)/4 = 64 by norm_num]
      exact mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
  · intro i
    have h := hCoeff (j := 1) (a := 8) (by norm_num) (by norm_num)
      (by linarith only [Real.exp_nonneg K,Real.exp_nonneg 64])
    simp only [one_mul] at h
    have hh : ‖⟪f 0,f 1⟫_ℝ‖ ≤ (R^2*Real.exp 8)*Real.exp (-d i) := by
      fin_cases i
      · change ‖⟪f 0,f 1⟫_ℝ‖ ≤ _*Real.exp (-d 0)
        exact hInner.trans ((mul_le_mul (hLin 0) (hFull 1) (norm_nonneg _) (by positivity)).trans_eq (by ring))
      · change ‖⟪f 0,f 1⟫_ℝ‖ ≤ _*Real.exp (-d 1)
        exact hInner.trans ((mul_le_mul (hFull 0) (hLin 1) (norm_nonneg _) hR).trans_eq (by ring))
    exact hh.trans (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _))

end FixedMass
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Scan
open TwoLoop.Return.FinitePart
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance segPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1100000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {n : ℕ}

open Force


theorem segment_raw_pair_spread (φ χ : UnitTorusMollifier) {α : ℝ} (hα : 0 < α) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (i : Cutoff)
      {r : ℝ} (hr : 0 < r), i.ε ≤ M*r → α*r^2 ≤ 1 →
      let ht := mul_pos hα (sq_pos_of_pos hr)
      Spread γ r (C*(coupling i.strength i.ε)^2) (rawPair W (segment φ χ t₀ ht₀) i ht) := by
  let H := (segment φ χ 0 ⟨le_rfl,zero_le_one⟩).radius*M/Real.sqrt α
  have hH : 0 ≤ H := div_nonneg (mul_nonneg (segment φ χ 0 ⟨le_rfl,zero_le_one⟩).radius_nonneg hM) (by positivity)
  obtain ⟨C,hC,hTest⟩ := segment_heatNoiseTest_inner_exp_bounds hH
  refine ⟨C*α⁻¹^6,(4*Real.sqrt α)⁻¹,by positivity,by positivity,?_⟩
  intro t₀ ht₀ Ω _ P W i r hr hmr ht₁ hτ a j k
  let ε := i.ε
  have hε := i.positive
  let g := coupling i.strength i.ε
  let V (ω : Ω) := torusMultiplication ((g:ℂ) • (segment φ χ t₀ ht₀).sample W ε ω)
  let τ := α*r^2
  let x (i : Fin 2) := a (i,false)
  let y (i : Fin 2) := a (i,true)
  let f (i : Fin 2) : RealTorusL2 := ∫ u, unitHeatNoiseTest hτ (x i) (y i) u • (segment φ χ t₀ ht₀).test hε u
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hsqrt : Real.sqrt τ = Real.sqrt α*r := by
    change Real.sqrt (α*r^2) = _
    rw [Real.sqrt_mul hα.le,Real.sqrt_sq hr.le]
  have hReach : ε*(segment φ χ t₀ ht₀).radius ≤ H*Real.sqrt τ := by
    dsimp only [H]
    rw [hsqrt,← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr hα).ne']
    exact (mul_le_mul_of_nonneg_right hmr (segment φ χ 0 ⟨le_rfl,zero_le_one⟩).radius_nonneg).trans_eq (by ring)
  have hPoint := hTest (segment φ χ t₀ ht₀) hε hτ ht₁ hReach x y
  let D := max (dist (x 0) (y 0)/Real.sqrt τ)
    (max (dist (x 1) (y 1)/Real.sqrt τ) (dist (x 0) (x 1)/Real.sqrt τ))
  have hAll : ‖⟪f 0,f 1⟫_ℝ‖ ≤ C*τ⁻¹^6*Real.exp (-D) := by
    rcases max_cases (dist (x 0) (y 0)/Real.sqrt τ)
        (max (dist (x 1) (y 1)/Real.sqrt τ) (dist (x 0) (x 1)/Real.sqrt τ)) with h | h
    · simpa only [D,h.1] using hPoint.2 0
    · rcases max_cases (dist (x 1) (y 1)/Real.sqrt τ) (dist (x 0) (x 1)/Real.sqrt τ) with h' | h'
      · simpa only [D,h.1,h'.1] using hPoint.2 1
      · simpa only [D,h.1,h'.1] using hPoint.1
  have h₀ : dist (x 0) (y 0) ≤ D*Real.sqrt τ := (div_le_iff₀ hs).mp (le_max_left _ _)
  have h₁ : dist (x 1) (y 1) ≤ D*Real.sqrt τ :=
    (div_le_iff₀ hs).mp ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ : dist (x 0) (x 1) ≤ D*Real.sqrt τ :=
    (div_le_iff₀ hs).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hD₀ : 0 ≤ D*Real.sqrt τ := dist_nonneg.trans h₀
  have hA (p : Fin 2 × Bool) : dist (a p) (x 0) ≤ 2*(D*Real.sqrt τ) := by
    rcases p with ⟨i,b⟩
    fin_cases i <;> cases b
    · change dist (x 0) (x 0) ≤ _
      rw [dist_self]
      linarith
    · change dist (y 0) (x 0) ≤ _
      rw [dist_comm]
      linarith
    · change dist (x 1) (x 0) ≤ _
      rw [dist_comm]
      linarith
    · change dist (y 1) (x 0) ≤ _
      have h := dist_triangle (y 1) (x 1) (x 0)
      rw [dist_comm (y 1) (x 1),dist_comm (x 1) (x 0)] at h
      linarith only [h,h₁,h₂]
  have hDiam : dist (a j) (a k) ≤ 4*(D*Real.sqrt τ) := by
    have h := dist_triangle (a j) (x 0) (a k)
    rw [dist_comm (x 0) (a k)] at h
    linarith only [h,hA j,hA k]
  have hRate : (4*Real.sqrt α)⁻¹*(dist (a j) (a k)/r) ≤ D := by
    rw [inv_mul_eq_div,div_div]
    have hp : 0 < r*(4*Real.sqrt α) := by positivity
    apply (div_le_iff₀ hp).2
    rw [hsqrt] at hDiam
    exact hDiam.trans_eq (by ring)
  have hSlot (i : Fin 2) :
      (fun ω ↦ physicalHeatSmoothedKernel hτ (V ω) (x i,y i)) =ᵐ[(P:Measure Ω)]
        fun ω ↦ ((g*W.evaluate (f i) ω : ℝ) : ℂ) := by
    filter_upwards [ae_physicalHeatSmoothed_microscopicNoise_eq_evaluate W (segment φ χ t₀ ht₀) hε hτ g (x i) (y i)] with ω hω
    have hReal : ((physicalHeatSmoothedKernel hτ (V ω) (x i,y i)).re : ℂ) =
        physicalHeatSmoothedKernel hτ (V ω) (x i,y i) := by
      change ((physicalHeatSmoothedKernel hτ (torusMultiplication ((g:ℂ) • (segment φ χ t₀ ht₀).sample W ε ω))
        (x i,y i)).re : ℂ) = _
      rw [physicalHeatSmoothedKernel_microscopicNoise_real W (segment φ χ t₀ ht₀) ε hτ g (x i) (y i) ω]
      simp only [Complex.ofReal_re]
    exact hReal.symm.trans (congrArg Complex.ofReal hω)
  have hMean (i : Fin 2) : (∫ ω, ((g*W.evaluate (f i) ω : ℝ) : ℂ) ∂(P:Measure Ω)) = 0 := by
    simp only [integral_complex_ofReal,integral_const_mul,whiteNoise_terminalMean_eq_zero W,mul_zero,Complex.ofReal_zero]
  have hCov : rawPair W (segment φ χ t₀ ht₀) i hτ a = ((g^2*⟪f 0,f 1⟫_ℝ : ℝ) : ℂ) := by
    rw [rawPair_eq]
    unfold physicalHeatCumulant
    rw [uvOrderedCumulant_congr_ae _ _ hSlot,uvOrderedCumulant_two,hMean,hMean,zero_mul,sub_zero]
    have hMul (ω : Ω) : ((g*W.evaluate (f 0) ω : ℝ):ℂ)*((g*W.evaluate (f 1) ω : ℝ):ℂ) =
        ((g^2*(W.evaluate (f 0) ω*W.evaluate (f 1) ω) : ℝ):ℂ) := by push_cast; ring
    simp_rw [hMul,integral_complex_ofReal,integral_const_mul,W.integral_noise_product]
  change ‖rawPair W (segment φ χ t₀ ht₀) i hτ a‖ ≤ C*α⁻¹^6*g^2/r^(6*2:ℕ) * _
  rw [hCov,Complex.norm_real,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hAll (sq_nonneg _)).trans ?_
  have hScale : g^2*(C*τ⁻¹^6) = C*α⁻¹^6*g^2/r^(6*2:ℕ) := by
    dsimp only [τ]
    field_simp [hα.ne',hr.ne']
    ring
  rw [← mul_assoc,hScale]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hRate)) (by positivity)

end Critical.Shield.Alarm.OffBall.Source.Boot
