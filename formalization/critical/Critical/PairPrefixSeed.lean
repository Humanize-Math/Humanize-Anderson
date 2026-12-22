import Critical.ContactSeedHeight
import FixedMass.PhysicalInitialGaussianCovarianceNorm

/-! Initial covariance for the sampled Gaussian potential, with a
variable ratio of the two radii. This is the four-endpoint version of
FixedMass.UnitTorusMollifier.exists_initialGaussianCovariance_point_bound. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Scan
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance pairPrefixSeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 860000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {n : ℕ}

open Force

def rawPair (i : Cutoff) {t : ℝ} (ht : 0 < t) (z : Ends (Fin 2)) :=
  uvOrderedCumulant (normalProduct P : Measure (Ω × ℝ))
    (fun j => rawEntry i ht (z (j,false),z (j,true)) ∘ Resampling.field φ W i)

theorem rawPair_eq (i : Cutoff) {t : ℝ} (ht : 0 < t) (z : Ends (Fin 2)) :
    rawPair W φ i ht z = physicalHeatCumulant (P : Measure Ω) ht
      (fun _ : Fin 2 => fun ω => torusMultiplication
        ((coupling i.strength i.ε : ℂ) • φ.sample W i.ε ω)) z := by
  have hm : MeasurePreserving (Resampling.field φ W i)
      (normalProduct P : Measure (Ω × ℝ)) ((P : Measure Ω).map (φ.sample W i.ε)) :=
    ⟨Resampling.field_measurable φ W i,Resampling.field_law φ W i⟩
  have hs : MeasurePreserving (φ.sample W i.ε) (P : Measure Ω) ((P : Measure Ω).map (φ.sample W i.ε)) :=
    ⟨φ.measurable_sample W _,rfl⟩
  rw [rawPair,uvOrderedCumulant_comp_measurePreserving hm _ (fun j => raw_meas i ht (z (j,false),z (j,true))),
    ← uvOrderedCumulant_comp_measurePreserving hs _ (fun j => raw_meas i ht (z (j,false),z (j,true)))]
  unfold physicalHeatCumulant
  congr 1
  funext j ω
  rw [Function.comp_apply,rawEntry,φ.rawPotential_sample_eq_smul]

theorem raw_pair_spread (φ : UnitTorusMollifier) {α : ℝ} (hα : 0 < α) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (i : Cutoff)
      {r : ℝ} (hr : 0 < r), i.ε ≤ M*r → α*r^2 ≤ 1 →
      let ht := mul_pos hα (sq_pos_of_pos hr)
      Spread γ r (C*(coupling i.strength i.ε)^2) (rawPair W φ i ht) := by
  let H := φ.radius*M/Real.sqrt α
  have hH : 0 ≤ H := div_nonneg (mul_nonneg φ.radius_nonneg hM) (by positivity)
  obtain ⟨C,hC,hTest⟩ := φ.exists_heatNoiseTest_inner_exp_bounds hH
  refine ⟨C*α⁻¹^6,(4*Real.sqrt α)⁻¹,by positivity,by positivity,?_⟩
  intro Ω _ P W i r hr hmr ht₁ hτ a j k
  let ε := i.ε
  have hε := i.positive
  let g := coupling i.strength i.ε
  let V (ω : Ω) := torusMultiplication ((g:ℂ) • φ.sample W ε ω)
  let τ := α*r^2
  let x (i : Fin 2) := a (i,false)
  let y (i : Fin 2) := a (i,true)
  let f (i : Fin 2) : RealTorusL2 := ∫ u, unitHeatNoiseTest hτ (x i) (y i) u • φ.test hε u
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hsqrt : Real.sqrt τ = Real.sqrt α*r := by
    change Real.sqrt (α*r^2) = _
    rw [Real.sqrt_mul hα.le,Real.sqrt_sq hr.le]
  have hReach : ε*φ.radius ≤ H*Real.sqrt τ := by
    dsimp only [H]
    rw [hsqrt,← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr hα).ne']
    exact (mul_le_mul_of_nonneg_right hmr φ.radius_nonneg).trans_eq (by ring)
  have hPoint := hTest hε hτ ht₁ hReach x y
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
    filter_upwards [ae_physicalHeatSmoothed_microscopicNoise_eq_evaluate W φ hε hτ g (x i) (y i)] with ω hω
    have hReal : ((physicalHeatSmoothedKernel hτ (V ω) (x i,y i)).re : ℂ) =
        physicalHeatSmoothedKernel hτ (V ω) (x i,y i) := by
      change ((physicalHeatSmoothedKernel hτ (torusMultiplication ((g:ℂ) • φ.sample W ε ω))
        (x i,y i)).re : ℂ) = _
      rw [physicalHeatSmoothedKernel_microscopicNoise_real W φ ε hτ g (x i) (y i) ω]
      simp only [Complex.ofReal_re]
    exact hReal.symm.trans (congrArg Complex.ofReal hω)
  have hMean (i : Fin 2) : (∫ ω, ((g*W.evaluate (f i) ω : ℝ) : ℂ) ∂(P:Measure Ω)) = 0 := by
    simp only [integral_complex_ofReal,integral_const_mul,whiteNoise_terminalMean_eq_zero W,mul_zero,Complex.ofReal_zero]
  have hCov : rawPair W φ i hτ a = ((g^2*⟪f 0,f 1⟫_ℝ : ℝ) : ℂ) := by
    rw [rawPair_eq]
    unfold physicalHeatCumulant
    rw [uvOrderedCumulant_congr_ae _ _ hSlot,uvOrderedCumulant_two,hMean,hMean,zero_mul,sub_zero]
    have hMul (ω : Ω) : ((g*W.evaluate (f 0) ω : ℝ):ℂ)*((g*W.evaluate (f 1) ω : ℝ):ℂ) =
        ((g^2*(W.evaluate (f 0) ω*W.evaluate (f 1) ω) : ℝ):ℂ) := by push_cast; ring
    simp_rw [hMul,integral_complex_ofReal,integral_const_mul,W.integral_noise_product]
  change ‖rawPair W φ i hτ a‖ ≤ C*α⁻¹^6*g^2/r^(6*2:ℕ) * _
  rw [hCov,Complex.norm_real,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hAll (sq_nonneg _)).trans ?_
  have hScale : g^2*(C*τ⁻¹^6) = C*α⁻¹^6*g^2/r^(6*2:ℕ) := by
    dsimp only [τ]
    field_simp [hα.ne',hr.ne']
    ring
  rw [← mul_assoc,hScale]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hRate)) (by positivity)

end Critical.Shield.Alarm.OffBall.Source.Boot
