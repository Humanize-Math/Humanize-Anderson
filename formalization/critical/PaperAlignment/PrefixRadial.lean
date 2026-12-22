import Critical.JointCellStart

/-! Thermal version of JointCellRadial, allowing any strictly positive
lower fraction of the initial heat scale. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Decay
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000
variable {δ κ : ℝ} (φ : UnitTorusMollifier)
private theorem thermal_local {σ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r : ℝ} (_hr : 0 < r), r ≤ 1 → ∀ {t : ℝ} (ht : 0 < t),
      2 * t ≤ 1 → σ*r^2 ≤ t → t ≤ r^2/4 →
      ∀ {a : RealAxis.HeatSymbol} {d : Kinetic} (p : Medium a d (r^2) δ),
      p.Transfer r κ → ∀ (U : ScreeningPotentialSection Ω) (ω : Ω),
      ∀ (x y : UnitTorus) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      (∀ z, |U.value (ω,z)| ≤ a * Real.exp ((2*κ/3) * (dist z x / r))) →
      (∀ z, |U.value (ω,z)| ≤ b * Real.exp ((2*κ/3) * (dist z y / r))) →
      r ^ 6 * ‖physicalHeatSmoothedKernel ht
        (U.operator ω * p.step.R * U.operator ω) (x,y)‖ ≤
        C * (r ^ 2 * a) * (r ^ 2 * b) * Real.exp (-((2*κ/3) * (dist x y / r))) := by
  obtain ⟨D,hD,hHeat⟩ := exists_norm_weighted_restricted_physicalHeatVector_le_interval
    (β := 1/4) hσ
    (show 0 ≤ 2 * κ by positivity)
  let γ := 2 * κ / 3
  let C := (2 / δ) * D ^ 2
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro Ω _ r hr hr₁ t ht hr₃ ht₁ ht₂ _ _ p hp U ω x y a b ha hb hLocalX hLocalY
  let R := p.step.R
  let T (u : UnitTorus) := screeningDistanceWeight u r κ
  let W (u : UnitTorus) := torusMultiplication (unitTorusExponentialWeight (T u))
  let F (u : UnitTorus) := physicalHeatVector ht u
  have hF (u : UnitTorus) : ‖torusMultiplication (unitTorusExponentialWeight
      (screeningDistanceWeight u r (2*κ))) (F u)‖ ≤ D * r⁻¹ ^ 2 := by
    simpa only [F,restrictedTorusL2_univ] using hHeat hr ht hr₁ hr₃
      (by linarith only [ht₁]) (by linarith only [ht₂]) u univ MeasurableSet.univ
  have hWU (u : UnitTorus) {q : ℝ} (hq : 0 ≤ q)
      (hLocal : ∀ z, |U.value (ω,z)| ≤ q * Real.exp (γ * (dist z u / r))) :
      ‖W u (U.operator ω (F u))‖ ≤ q * (D * r⁻¹ ^ 2) := by
    refine (norm_weighted_screeningMultiplier_le U ω (T u) (screeningDistanceWeight u r (2*κ)) ?_
      (F u)).trans (mul_le_mul_of_nonneg_left (hF u) hq)
    intro z
    have h₀ : γ * (dist z u / r) ≤ T u z := by
      convert (screeningDistanceWeight_bounds u z hr hr₁ hκ.le).1 using 1
      dsimp only [γ]
      ring
    have h₁ : screeningDistanceWeight u r (2 * κ) z = T u z + T u z := by
      change (2 * κ / r) * _ = (κ / r) * _ + (κ / r) * _
      ring
    rw [h₁, Real.exp_add]
    calc
      _ ≤ Real.exp (T u z) * (q * Real.exp (γ * (dist z u / r))) :=
        mul_le_mul_of_nonneg_left (hLocal z) (Real.exp_nonneg _)
      _ ≤ Real.exp (T u z) * (q * Real.exp (T u z)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₀) hq) (Real.exp_nonneg _)
      _ = _ := by ring
  have hR : ‖W y (R (U.operator ω (F y)))‖ ≤ (2 / δ * r ^ 2) * (b * (D * r⁻¹ ^ 2)) :=
    (uncap hr hκ hp y _).trans
      (mul_le_mul_of_nonneg_left (hWU y hb hLocalY) (show 0 ≤ 2 / δ * r ^ 2 by positivity))
  have hInner := norm_inner_radial_weight_le hr hr₁ hκ.le x y (U.operator ω (F x)) (R (U.operator ω (F y)))
  change ‖⟪U.operator ω (F x), R (U.operator ω (F y))⟫_ℂ‖ ≤
    Real.exp (-(κ/r)*(2*dist x y/3)) * ‖W x (U.operator ω (F x))‖ * ‖W y (R (U.operator ω (F y)))‖ at hInner
  have hExponent : -(κ/r)*(2*dist x y/3) = -(γ * (dist x y / r)) := by dsimp only [γ]; ring
  rw [hExponent] at hInner
  change r^6 * ‖⟪F x,U.operator ω (R (U.operator ω (F y)))⟫_ℂ‖ ≤ _
  rw [← U.operator_inner_symmetric ω]
  refine (mul_le_mul_of_nonneg_left (hInner.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (hWU x ha hLocalX) (Real.exp_nonneg _)) hR (norm_nonneg _) (by positivity)))
    (pow_nonneg hr.le _)).trans_eq ?_
  dsimp only [C,γ]
  field_simp [hr.ne',hδ.ne']
  ring

private theorem thermal_tail {σ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ D C : ℝ, 0 < D ∧ 1 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      {B r counterterm : ℝ} (hB : 0 ≤ B) (i : Cutoff), i.ε * (2 * (φ.radius + 3)) < 1 →
      ∀ (_hr : 0 < r), r ≤ i.ε → ∀ {t : ℝ} (ht : 0 < t),
      2 * t ≤ 1 → σ*r^2 ≤ t → t ≤ r^2/4 →
      ∀ {a : RealAxis.HeatSymbol} {d : Kinetic} (p : Ω × ℝ → Medium a d (r^2) δ),
      (∀ ω, (p ω).Transfer r κ) → ∀ (x y : UnitTorus) (u : ℝ), 1 ≤ u →
      let U := clampedScreeningInitial hB i.strength i.ε counterterm (Resampling.field φ W i)
        (Resampling.field_measurable φ W i)
      let Q (ω : Ω × ℝ) := physicalHeatSmoothedKernel ht
        (U.operator ω * (p ω).step.R * U.operator ω) (x,y)
      (normalProduct P : Measure (Ω × ℝ))
        {ω | D * (coupling i.strength i.ε + r ^ 2 * |counterterm|)^2 * u^2 *
          Real.exp (-((2*κ/3) * (dist x y / r))) < r ^ 6 * ‖Q ω‖} ≤
            ENNReal.ofReal (C * Real.exp (-(u ^ 2))) := by
  let γ := 2*κ/3
  have hγ : 0 < γ := by unfold γ; positivity
  obtain ⟨A,hA,hQ⟩ := thermal_local hσ hδ hκ
  obtain ⟨C,hC,hTail⟩ := exists_microscopicNoise_exponentialEnvelope_tail hγ
    (by norm_num : (0:ℝ) ≤ 1)
  obtain ⟨Lip,hLip,hL⟩ := φ.exists_lipschitz_bound
  let M := 66 * physicalNoiseScale φ.radius φ.bound Lip
  have hφB := (abs_nonneg (φ.φ 0)).trans (φ.bounded 0)
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (physicalNoiseScale_pos φ.radius_nonneg hφB hLip).le
  let D := 1 + A * (1 + M)^2
  refine ⟨D,1+2*C,by dsimp only [D]; positivity,le_add_of_nonneg_right (by positivity),?_⟩
  intro Ω _ P W B r counterterm hB i hClear hr hrε t ht hr₃ ht₁ ht₂ _ _ p hp x y u hu U Q
  let ε := i.ε
  let strength := i.strength
  have hε : 0 < ε := i.positive
  have hStrength : 0 ≤ strength := i.coupling_pos.le
  let ξ (z : UnitTorus) (ω : Ω) := (φ.sample W ε ω z).re
  have hξCont (ω : Ω) : Continuous (fun z ↦ ξ z ω) := Complex.continuous_re.comp (φ.sample W ε ω).continuous
  have hξTest (z : UnitTorus) : ξ z =ᵐ[(P : Measure Ω)] W.evaluate (microscopicNoiseTest hε φ.radius_nonneg
      φ.smooth.continuous.measurable φ.support φ.bounded z) := by
    filter_upwards [φ.sample_ae W hε z] with ω hω
    simpa only [ξ,Complex.ofReal_re] using congrArg Complex.re hω
  let g := coupling strength ε
  let a := g * (M / ε ^ 2 * u) + |counterterm|
  have hg : 0 ≤ g := div_nonneg hStrength (Real.sqrt_nonneg _)
  have hu₀ := zero_le_one.trans hu
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  let E (w : UnitTorus) := {f : FieldSample | ∃ z, (M / ε ^ 2 * u) *
    Real.exp (γ * (dist z w / r)) < |(f z).re|}
  have hE (w) : MeasurableSet (E w) := by
    apply IsOpen.measurableSet
    unfold E
    rw [setOf_exists]
    apply isOpen_iUnion
    intro z
    exact isOpen_lt continuous_const
      (Complex.continuous_re.comp (ContinuousMap.evalCLM ℂ z).continuous).abs
  let Bad (w : UnitTorus) := Resampling.field φ W i ⁻¹' E w
  have hBad (w) : (normalProduct P : Measure (Ω × ℝ)) (Bad w) ≤
      ENNReal.ofReal (C * Real.exp (-(u ^ 2))) := by
    unfold Bad
    rw [← Measure.map_apply (Resampling.field_measurable φ W i) (hE w),Resampling.field_law,
      Measure.map_apply (φ.measurable_sample W _) (hE w)]
    have h := hTail hε φ.radius_nonneg hφB hLip hClear hr (by simpa using hrε) w W
      φ.smooth.continuous.measurable φ.support φ.bounded hL ξ hξCont hξTest u hu
    have hM' : (66 * (physicalNoiseScale φ.radius φ.bound Lip / ε ^ 2)) = M / ε ^ 2 := by
      dsimp only [M]
      ring
    rw [hM'] at h
    exact h
  have hLocal (w : UnitTorus) (ω : Ω × ℝ) (hGood : ω ∉ Bad w) (z : UnitTorus) :
      |U.value (ω,z)| ≤ a * Real.exp (γ * (dist z w / r)) := by
    have hBound : |(Resampling.field φ W i ω z).re| ≤ (M / ε ^ 2 * u) * Real.exp (γ * (dist z w / r)) :=
      le_of_not_gt (fun hz ↦ hGood ⟨z,hz⟩)
    have hOne : 1 ≤ Real.exp (γ * (dist z w / r)) := Real.one_le_exp (by positivity)
    change |(clampedPotential B strength ε (Resampling.field φ W i ω) z).re - counterterm| ≤ _
    refine (abs_sub _ _).trans ((add_le_add_right (abs_clampedPotential_re_le hB strength _ z) _).trans ?_)
    change |g * (Resampling.field φ W i ω z).re| + |counterterm| ≤ _
    rw [abs_mul, abs_of_nonneg hg]
    calc
      _ ≤ g * ((M / ε ^ 2 * u) * Real.exp (γ * (dist z w / r))) +
          |counterterm| * Real.exp (γ * (dist z w / r)) := add_le_add (mul_le_mul_of_nonneg_left hBound hg)
          (le_mul_of_one_le_right (abs_nonneg _) hOne)
      _ = _ := by dsimp only [a]; ring
  have hSizeA : r ^ 2 * a ≤ (1+M) * (g + r ^ 2 * |counterterm|) * u := by
    have h₀ : r^2 * (g*(M/ε^2*u)) ≤ ε^2 * (g*(M/ε^2*u)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hrε 2) (by positivity)
    rw [show ε^2 * (g*(M/ε^2*u)) = M*g*u by field_simp; ring] at h₀
    unfold a
    have h₁ := le_mul_of_one_le_right (by positivity : 0 ≤ r^2 * |counterterm|) hu
    have h₂ : 0 ≤ M*(r^2*|counterterm|)*u := by positivity
    linarith only [h₀,h₁,h₂,mul_nonneg hg hu₀]
  have hFinal (ω : Ω × ℝ) (hx : ω ∉ Bad x) (hy : ω ∉ Bad y) : r ^ 6 * ‖Q ω‖ ≤
      D * (g + r ^ 2 * |counterterm|)^2 * u^2 * Real.exp (-(γ * (dist x y / r))) := by
    have h := hQ hr (hrε.trans i.small.le) ht hr₃ ht₁ ht₂ (p ω) (hp ω) U ω x y ha ha (hLocal x ω hx) (hLocal y ω hy)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    rw [mul_assoc, ← pow_two]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hSizeA 2) hA).trans ?_
    rw [mul_pow,mul_pow,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num)) (sq_nonneg _)) (sq_nonneg _)
  have hCover : {ω | D * (g + r ^ 2 * |counterterm|)^2 * u^2 * Real.exp (-(γ * (dist x y / r))) <
      r ^ 6 * ‖Q ω‖} ⊆ Bad x ∪ Bad y := by
    intro ω hω
    by_cases hx : ω ∈ Bad x
    · exact Or.inl hx
    exact Or.inr (Classical.byContradiction fun hy => (not_lt.mpr (hFinal ω hx hy)) hω)
  refine (measure_mono hCover).trans ((measure_union_le _ _).trans ((add_le_add (hBad x) (hBad y)).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hPos := Real.exp_pos (-(u ^ 2))
  nlinarith only [hPos]

theorem thermal_moments {σ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hκ : 0 < κ)
    {H : ℝ} (hH : 0 < H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      {B r counterterm : ℝ} (hB : 0 ≤ B) (i : Cutoff), i.ε * (2 * (φ.radius + 3)) < 1 →
      1 ≤ i.length → (coupling i.strength i.ε + r ^ 2 * |counterterm|)^2 ≤ H/i.length →
      ∀ (_hr : 0 < r), r ≤ i.ε → ∀ {t : ℝ} (ht : 0 < t),
      2 * t ≤ 1 → σ*r^2 ≤ t → t ≤ r^2/4 →
      ∀ {a : RealAxis.HeatSymbol} {d : Kinetic} (p : Ω × ℝ → Medium a d (r^2) δ),
      (∀ ω, (p ω).Transfer r κ) → ∀ {T : Type} [MeasurableSpace T]
      {Y : Ω × ℝ → T} {F : T → Test}, Measurable Y → Measurable (joint F) →
      let U := clampedScreeningInitial hB i.strength i.ε counterterm (Resampling.field φ W i)
        (Resampling.field_measurable φ W i)
      (∀ ω, F (Y ω) = raw ht (U.operator ω * (p ω).step.R * U.operator ω)) →
      ∀ k, Moments (normalProduct P : Measure (Ω × ℝ)) Y F r i.length C k := by
  obtain ⟨D,A,hD,hA,htail⟩ := thermal_tail φ hσ hδ hκ
  let γ := 2*κ/3
  have hγ : 0 < γ := by unfold γ; positivity
  have hpos : 0 < loss γ := by unfold loss; positivity
  let J := D*H*loss γ
  have hj : 0 < J := by unfold J; positivity
  refine ⟨(1+A*Real.exp 1)^2 * J * 2,by positivity,?_⟩
  intro Ω _ P W B r counterterm hB i hclear hl hsize hr hrε t ht ht₃ ht₁ ht₂ a d p hp T _ Y F hy hf U he k x y n hn
  have hm' : Measurable (joint (F ∘ Y)) :=
    hf.comp (measurable_fst.prodMk (hy.comp measurable_snd))
  have hF : Measurable (envelopeAt F Y r x y) :=
    (measurable_physicalKernelScaleEnvelope hr _ hm').comp (measurable_const.prodMk measurable_id)
  refine power_estimate hF hj hA hl (fun u hu => ?_) hn k
  refine (measure_mono ?_).trans (htail W (counterterm:=counterterm) hB i hclear hr hrε ht ht₃ ht₁ ht₂ p hp x y u hu)
  intro ω hω
  let Q := physicalHeatSmoothedKernel ht (U.operator ω * (p ω).step.R * U.operator ω) (x,y)
  let N := (1+dist x y/r)^16
  have hn' : 0 < N := by unfold N; positivity
  change J/i.length*u^2 < ‖r^6*N*F (Y ω) (x,y)‖ at hω
  rw [he ω] at hω
  change J/i.length*u^2 < ‖r^6*N*Q.re‖ at hω
  rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ r^6*N),Real.norm_eq_abs] at hω
  let g := coupling i.strength i.ε + r^2*|counterterm|
  change D*g^2*u^2*Real.exp (-(γ*(dist x y/r))) < r^6*‖Q‖
  rw [← neg_mul]
  have h₀ : edge γ r x y * N ≤ loss γ := by
    apply (le_div_iff₀ hn').mp
    rw [div_eq_mul_inv]
    exact edge_polynomial hγ hr x y
  apply lt_of_mul_lt_mul_left _ hn'.le
  calc
    _ = D*g^2*u^2*(edge γ r x y * N) := by unfold edge; ring
    _ ≤ D*(H/i.length)*u^2*loss γ := mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize hD.le) (sq_nonneg u))
      h₀ (by unfold edge; positivity) (by have := i.length_pos; positivity)
    _ = J/i.length*u^2 := by unfold J; ring
    _ < r^6*N*|Q.re| := hω
    _ ≤ r^6*N*‖Q‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
    _ = _ := by ring

end Critical.Shield.Alarm.OffBall.Source.Boot

