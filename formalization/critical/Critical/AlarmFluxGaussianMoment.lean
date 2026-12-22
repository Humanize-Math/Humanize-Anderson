import Critical.AlarmFluxGaussian
import Critical.AlarmFluxCell
import Critical.JointScanMoment

/-! A single microscopic Gaussian factor suffices for the
marked field. The moment constant is independent of the mesh. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


variable {α δ κ : ℝ} (φ : UnitTorusMollifier)

theorem power_estimate {Z : Type} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]
    {F : Z → ℝ} (hf : Measurable F) {D A L : ℝ} (hd : 0 < D) (ha : 1 ≤ A)
    (hl : 1 ≤ L) (h : ∀ u ≥ 1, P {ω | D/Real.sqrt L * u < ‖F ω‖} ≤ ENNReal.ofReal (A*Real.exp (-(u^2))))
    {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω => |F ω|^n) P ∧
      (∫ ω, |F ω|^n ∂P) ≤ ((1+A*Real.exp 1)*D*amount L (1/Real.sqrt L) n) ^ n := by
  let B := (1+A*Real.exp 1)*D
  have hL := zero_lt_one.trans_le hl
  have hM : 0 < D/Real.sqrt L := by positivity
  have ht := eLpNorm_le_of_gaussian_envelope_tail P hf.norm (fun _ => norm_nonneg _) hM ha h hn
  have hb : 0 ≤ B := by unfold B; positivity
  have hb' : 0 ≤ B*amount L (1/Real.sqrt L) n := mul_nonneg hb (bound hl (by positivity) n)
  have hs : eLpNorm F n P ≤ ENNReal.ofReal (B*amount L (1/Real.sqrt L) n) := by
    rw [← eLpNorm_norm]
    refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold amount
    rw [mul_add B]
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hb (Increment.small_nonneg hl 8)))
    unfold B
    exact le_of_eq (by ring)
  have hmem : MemLp F n P := ⟨hf.aestronglyMeasurable,hs.trans_lt ENNReal.ofReal_lt_top⟩
  have hi : Integrable (fun ω => |F ω|^n) P := by
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs] using
      hmem.integrable_norm_rpow (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top _)
  refine ⟨hi,(eLpNorm_nonneg_nat_le_iff P (fun ω => abs_nonneg (F ω)) hb' hn hi).1 ?_⟩
  simpa only [← Real.norm_eq_abs,eLpNorm_norm] using hs

theorem initial_moments (hδ : 0 < δ) (hα : 0 < α) (hκ : 0 < κ)
    {H : ℝ} (hH : 0 < H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      {B r counterterm : ℝ} (hB : 0 ≤ B) (i : Cutoff), i.ε * (2 * (φ.radius + 3)) < 1 →
      1 ≤ i.length → (coupling i.strength i.ε + r ^ 2 * |counterterm|)^2 ≤ H^2/i.length →
      ∀ (hr : 0 < r), r ≤ i.ε → 2 * (α * r ^ 2) ≤ 1 → r^2*(B/i.ε^2 + |counterterm|) ≤ 1 →
      ∀ {a : RealAxis.HeatSymbol} {d : Kinetic} (p : Ω × ℝ → Medium a d (r^2) δ),
      (∀ ω, (p ω).Transfer r κ) → ∀ {T : Type} [MeasurableSpace T]
      {Y : Ω × ℝ → T} {F : T → Test}, Measurable Y → Measurable (joint F) →
      let U := clampedScreeningInitial hB i.strength i.ε counterterm (Resampling.field φ W i)
        (Resampling.field_measurable φ W i)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      (∀ ω, (p ω).U = -U.operator ω) →
      (∀ ω, F (Y ω) = (r^2)⁻¹ • raw ht (product (p ω)-1)) →
      Moments (normalProduct P : Measure (Ω × ℝ)) Y F r i.length C (1/Real.sqrt i.length) := by
  obtain ⟨D,A,hD,hA,htail⟩ := initial_tail φ hδ hα hκ
  let γ := 2*κ/3
  have hγ : 0 < γ := by unfold γ; positivity
  have hpos : 0 < loss γ := by unfold loss; positivity
  let J := D*H*loss γ
  have hj : 0 < J := by unfold J; positivity
  refine ⟨(1+A*Real.exp 1)*J,by positivity,?_⟩
  intro Ω _ P W B r counterterm hB i hclear hl hsize hr hrε ht₃ hclip a d p hp T _ Y F hy hf U ht hU he x y n hn
  have hm' : Measurable (joint (F ∘ Y)) :=
    hf.comp (measurable_fst.prodMk (hy.comp measurable_snd))
  have hF : Measurable (envelopeAt F Y r x y) :=
    (measurable_physicalKernelScaleEnvelope hr _ hm').comp (measurable_const.prodMk measurable_id)
  refine power_estimate hF hj hA hl (fun u hu => ?_) hn
  refine (measure_mono ?_).trans (htail W (counterterm:=counterterm) hB i hclear hr hrε ht₃ hclip p hp hU x y u hu)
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

