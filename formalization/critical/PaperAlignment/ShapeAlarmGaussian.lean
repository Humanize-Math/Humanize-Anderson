import PaperAlignment.ShapeAlarmRecord
import PaperAlignment.ShapeQuadratic

/-! Microscopic estimates with the common support, scale and Lipschitz bound. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxGaussianN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


variable {α δ κ : ℝ} (φ ψ : UnitTorusMollifier)

theorem segment_initial_tail (hδ : 0 < δ) (hα : 0 < α) (hκ : 0 < κ) :
    ∃ D C : ℝ, 0 < D ∧ 1 ≤ C ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      {B r counterterm : ℝ} (hB : 0 ≤ B) (i : Cutoff), i.ε * (2 * ((segment φ ψ t₀ ht₀).radius + 3)) < 1 →
      ∀ (hr : 0 < r), r ≤ i.ε → 2 * (α * r ^ 2) ≤ 1 →
      r^2*(B/i.ε^2 + |counterterm|) ≤ 1 →
      ∀ {a : RealAxis.HeatSymbol} {d : Kinetic} (p : Ω × ℝ → Medium a d (r^2) δ),
      (∀ ω, (p ω).Transfer r κ) →
      let U := clampedScreeningInitial hB i.strength i.ε counterterm (Resampling.field (segment φ ψ t₀ ht₀) W i)
        (Resampling.field_measurable (segment φ ψ t₀ ht₀) W i)
      (∀ ω, (p ω).U = -U.operator ω) → ∀ (x y : UnitTorus) (u : ℝ), 1 ≤ u →
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let Q (ω : Ω × ℝ) := physicalHeatSmoothedKernel ht
        (product (p ω)-1) (x,y)
      (normalProduct P : Measure (Ω × ℝ))
        {ω | D * (coupling i.strength i.ε + r ^ 2 * |counterterm|) * u *
          Real.exp (-((2*κ/3) * (dist x y / r))) < r ^ 4 * ‖Q ω‖} ≤
            ENNReal.ofReal (C * Real.exp (-(u ^ 2))) := by
  let γ := 2*κ/3
  have hγ : 0 < γ := by unfold γ; positivity
  obtain ⟨A,hA,hQ⟩ := initial_local hδ hα hκ
  obtain ⟨C,hC,hTail⟩ := exists_microscopicNoise_exponentialEnvelope_tail hγ
    (by norm_num : (0:ℝ) ≤ 1)
  obtain ⟨Lip,hLip,hL⟩ := Boot.segment_lip φ ψ
  let M := 66 * physicalNoiseScale (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩).radius (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩).bound Lip
  have hφB := (abs_nonneg ((segment φ ψ 0 ⟨le_rfl,zero_le_one⟩).φ 0)).trans ((segment φ ψ 0 ⟨le_rfl,zero_le_one⟩).bounded 0)
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (physicalNoiseScale_pos (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩).radius_nonneg hφB hLip).le
  let D := 1 + A * (1 + M)
  refine ⟨D,1+2*C,by dsimp only [D]; positivity,le_add_of_nonneg_right (by positivity),?_⟩
  intro t₀ ht₀ Ω _ P W B r counterterm hB i hClear hr hrε hr₃ hclip _ _ p hp U hU x y u hu ht Q
  have hφB : 0 ≤ (segment φ ψ t₀ ht₀).bound := hφB
  have hL := hL ht₀
  let ε := i.ε
  let strength := i.strength
  have hε : 0 < ε := i.positive
  have hStrength : 0 ≤ strength := i.coupling_pos.le
  let ξ (z : UnitTorus) (ω : Ω) := ((segment φ ψ t₀ ht₀).sample W ε ω z).re
  have hξCont (ω : Ω) : Continuous (fun z ↦ ξ z ω) := Complex.continuous_re.comp ((segment φ ψ t₀ ht₀).sample W ε ω).continuous
  have hξTest (z : UnitTorus) : ξ z =ᵐ[(P : Measure Ω)] W.evaluate (microscopicNoiseTest hε (segment φ ψ t₀ ht₀).radius_nonneg
      (segment φ ψ t₀ ht₀).smooth.continuous.measurable (segment φ ψ t₀ ht₀).support (segment φ ψ t₀ ht₀).bounded z) := by
    filter_upwards [(segment φ ψ t₀ ht₀).sample_ae W hε z] with ω hω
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
  let Bad (w : UnitTorus) := Resampling.field (segment φ ψ t₀ ht₀) W i ⁻¹' E w
  have hBad (w) : (normalProduct P : Measure (Ω × ℝ)) (Bad w) ≤
      ENNReal.ofReal (C * Real.exp (-(u ^ 2))) := by
    unfold Bad
    rw [← Measure.map_apply (Resampling.field_measurable (segment φ ψ t₀ ht₀) W i) (hE w),Resampling.field_law,
      Measure.map_apply ((segment φ ψ t₀ ht₀).measurable_sample W _) (hE w)]
    have h := hTail hε (segment φ ψ t₀ ht₀).radius_nonneg hφB hLip hClear hr (by simpa using hrε) w W
      (segment φ ψ t₀ ht₀).smooth.continuous.measurable (segment φ ψ t₀ ht₀).support (segment φ ψ t₀ ht₀).bounded hL ξ hξCont hξTest u hu
    have hM' : (66 * (physicalNoiseScale (segment φ ψ t₀ ht₀).radius (segment φ ψ t₀ ht₀).bound Lip / ε ^ 2)) = M / ε ^ 2 := by
      change 66 * (physicalNoiseScale (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩).radius
        (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩).bound Lip / ε ^ 2) = M / ε ^ 2
      dsimp only [M]
      ring
    rw [hM'] at h
    exact h
  have hLocal (w : UnitTorus) (ω : Ω × ℝ) (hGood : ω ∉ Bad w) (z : UnitTorus) :
      |U.value (ω,z)| ≤ a * Real.exp (γ * (dist z w / r)) := by
    have hBound : |(Resampling.field (segment φ ψ t₀ ht₀) W i ω z).re| ≤ (M / ε ^ 2 * u) * Real.exp (γ * (dist z w / r)) :=
      le_of_not_gt (fun hz ↦ hGood ⟨z,hz⟩)
    have hOne : 1 ≤ Real.exp (γ * (dist z w / r)) := Real.one_le_exp (by positivity)
    change |(clampedPotential B strength ε (Resampling.field (segment φ ψ t₀ ht₀) W i ω) z).re - counterterm| ≤ _
    refine (abs_sub _ _).trans ((add_le_add_right (abs_clampedPotential_re_le hB strength _ z) _).trans ?_)
    change |g * (Resampling.field (segment φ ψ t₀ ht₀) W i ω z).re| + |counterterm| ≤ _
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
  have hUniform (ω : Ω × ℝ) (z : UnitTorus) : |U.value (ω,z)| ≤ (r^2)⁻¹ := by
    change |(clampedPotential B strength ε (Resampling.field (segment φ ψ t₀ ht₀) W i ω) z).re - counterterm| ≤ _
    refine (abs_sub _ _).trans ((add_le_add_right ((Complex.abs_re_le_norm _).trans
      (clampedPotential_abs_le hB strength _ _)) _).trans ?_)
    rw [← one_div,le_div_iff₀ (sq_pos_of_pos hr),mul_comm]
    exact hclip
  have hFinal (ω : Ω × ℝ) (hx : ω ∉ Bad x) (hy : ω ∉ Bad y) : r ^ 4 * ‖Q ω‖ ≤
      D * (g + r ^ 2 * |counterterm|) * u * Real.exp (-(γ * (dist x y / r))) := by
    have h := hQ hr (hrε.trans i.small.le) hr₃ (p ω) (hp ω) U ω (hU ω) x y ha (hLocal x ω hx) (hLocal y ω hy) (hUniform ω)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    refine (mul_le_mul_of_nonneg_left hSizeA hA).trans ?_
    unfold D
    linarith only [mul_nonneg (add_nonneg hg (by positivity : 0 ≤ r^2*|counterterm|)) hu₀]
  have hCover : {ω | D * (g + r ^ 2 * |counterterm|) * u * Real.exp (-(γ * (dist x y / r))) <
      r ^ 4 * ‖Q ω‖} ⊆ Bad x ∪ Bad y := by
    intro ω hω
    by_cases hx : ω ∈ Bad x
    · exact Or.inl hx
    exact Or.inr (Classical.byContradiction fun hy => (not_lt.mpr (hFinal ω hx hy)) hω)
  refine (measure_mono hCover).trans ((measure_union_le _ _).trans ((add_le_add (hBad x) (hBad y)).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hPos := Real.exp_pos (-(u ^ 2))
  nlinarith only [hPos]

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxGaussianMomentN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


variable {α δ κ : ℝ} (φ ψ : UnitTorusMollifier)


theorem segment_initial_moments (hδ : 0 < δ) (hα : 0 < α) (hκ : 0 < κ)
    {H : ℝ} (hH : 0 < H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      {B r counterterm : ℝ} (hB : 0 ≤ B) (i : Cutoff), i.ε * (2 * ((segment φ ψ t₀ ht₀).radius + 3)) < 1 →
      1 ≤ i.length → (coupling i.strength i.ε + r ^ 2 * |counterterm|)^2 ≤ H^2/i.length →
      ∀ (hr : 0 < r), r ≤ i.ε → 2 * (α * r ^ 2) ≤ 1 → r^2*(B/i.ε^2 + |counterterm|) ≤ 1 →
      ∀ {a : RealAxis.HeatSymbol} {d : Kinetic} (p : Ω × ℝ → Medium a d (r^2) δ),
      (∀ ω, (p ω).Transfer r κ) → ∀ {T : Type} [MeasurableSpace T]
      {Y : Ω × ℝ → T} {F : T → Test}, Measurable Y → Measurable (joint F) →
      let U := clampedScreeningInitial hB i.strength i.ε counterterm (Resampling.field (segment φ ψ t₀ ht₀) W i)
        (Resampling.field_measurable (segment φ ψ t₀ ht₀) W i)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      (∀ ω, (p ω).U = -U.operator ω) →
      (∀ ω, F (Y ω) = (r^2)⁻¹ • raw ht (product (p ω)-1)) →
      Moments (normalProduct P : Measure (Ω × ℝ)) Y F r i.length C (1/Real.sqrt i.length) := by
  obtain ⟨D,A,hD,hA,htail⟩ := segment_initial_tail φ ψ hδ hα hκ
  let γ := 2*κ/3
  have hγ : 0 < γ := by unfold γ; positivity
  have hpos : 0 < loss γ := by unfold loss; positivity
  let J := D*H*loss γ
  have hj : 0 < J := by unfold J; positivity
  refine ⟨(1+A*Real.exp 1)*J,by positivity,?_⟩
  intro t₀ ht₀ Ω _ P W B r counterterm hB i hclear hl hsize hr hrε ht₃ hclip a d p hp T _ Y F hy hf U ht hU he x y n hn
  have hm' : Measurable (joint (F ∘ Y)) :=
    hf.comp (measurable_fst.prodMk (hy.comp measurable_snd))
  have hF : Measurable (envelopeAt F Y r x y) :=
    (measurable_physicalKernelScaleEnvelope hr _ hm').comp (measurable_const.prodMk measurable_id)
  refine power_estimate hF hj hA hl (fun u hu => ?_) hn
  refine (measure_mono ?_).trans (htail ht₀ W (counterterm:=counterterm) hB i hclear hr hrε ht₃ hclip p hp hU x y u hu)
  intro ω hω
  let Q := physicalHeatSmoothedKernel ht (product (p ω)-1) (x,y)
  let N := (1+dist x y/r)^16
  have hn' : 0 < N := by unfold N; positivity
  change J/Real.sqrt i.length*u < ‖r^6*N*F (Y ω) (x,y)‖ at hω
  rw [he ω] at hω
  change J/Real.sqrt i.length*u < ‖r^6*N*((r^2)⁻¹*Q.re)‖ at hω
  rw [show r^6*N*((r^2)⁻¹*Q.re) = r^4*N*Q.re by field_simp; ring,
    norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ r^4*N),Real.norm_eq_abs] at hω
  let g := coupling i.strength i.ε + r^2*|counterterm|
  have hg : 0 ≤ g := add_nonneg (div_nonneg i.coupling_pos.le (Real.sqrt_nonneg _)) (by positivity)
  have hu₀ := zero_le_one.trans hu
  have h₁ : g ≤ H/Real.sqrt i.length := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, Real.sq_sqrt i.length_pos.le]
    exact hsize
  change D*g*u*Real.exp (-(γ*(dist x y/r))) < r^4*‖Q‖
  rw [← neg_mul]
  have h₀ : edge γ r x y * N ≤ loss γ := by
    apply (le_div_iff₀ hn').mp
    rw [div_eq_mul_inv]
    exact edge_polynomial hγ hr x y
  apply lt_of_mul_lt_mul_left _ hn'.le
  calc
    _ = D*g*u*(edge γ r x y * N) := by unfold edge; ring
    _ ≤ D*(H/Real.sqrt i.length)*u*loss γ := mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hD.le) hu₀)
      h₀ (by unfold edge; positivity) (by positivity)
    _ = J/Real.sqrt i.length*u := by unfold J; ring
    _ < r^4*N*|Q.re| := hω
    _ ≤ r^4*N*‖Q‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
    _ = _ := by ring

end Critical.Shield.Alarm.OffBall.Source.Mark
end
