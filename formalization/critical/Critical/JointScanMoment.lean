import Critical.JointScanStart
import Critical.JointOffRoughTail

/-! Initial quadratic moments after resampling. The scale of the
coupling and counterterm is separated from the probability bound. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Decay
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 690000


variable {α δ κ : ℝ} (φ : UnitTorusMollifier)

theorem power_estimate {Z : Type} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]
    {F : Z → ℝ} (hf : Measurable F) {D A L : ℝ} (hd : 0 < D) (ha : 1 ≤ A)
    (hl : 1 ≤ L) (h : ∀ u ≥ 1, P {ω | D/L * u^2 < ‖F ω‖} ≤ ENNReal.ofReal (A*Real.exp (-(u^2))))
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Integrable (fun ω => |F ω|^n) P ∧
      (∫ ω, |F ω|^n ∂P) ≤ scalar ((1+A*Real.exp 1)^2 * D * 2) L k n ^ n := by
  let B := (1+A*Real.exp 1)^2 * D * 2
  have hL := zero_lt_one.trans_le hl
  have hM : 0 < D/L := div_pos hd hL
  have ht := eLpNorm_le_of_square_envelope_tail P hf (Real.sqrt_pos.mpr hM) ha
    (by rw [Real.sq_sqrt hM.le]; exact h) hn
  rw [Real.sq_sqrt hM.le] at ht
  have hlog := Real.log_nonneg hl
  have hb : 0 ≤ B := by unfold B; positivity
  have hb' : 0 ≤ scalar B L k n := by unfold scalar; positivity
  have hs : eLpNorm F n P ≤ ENNReal.ofReal (scalar B L k n) := by
    refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold scalar
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ B*(1+Real.log L)^k/L))
    unfold B
    exact le_of_eq (by ring)
  have hmem : MemLp F n P := ⟨hf.aestronglyMeasurable,hs.trans_lt ENNReal.ofReal_lt_top⟩
  have hi : Integrable (fun ω => |F ω|^n) P := by
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs] using
      hmem.integrable_norm_rpow (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top _)
  refine ⟨hi,(eLpNorm_nonneg_nat_le_iff P (fun ω => abs_nonneg (F ω)) hb' hn hi).1 ?_⟩
  simpa only [← Real.norm_eq_abs,eLpNorm_norm] using hs

theorem quadratic_moments (hδ : 0 < δ) (hα : 0 < α) (hκ : 0 < κ)
    {H : ℝ} (hH : 0 < H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      {B r counterterm : ℝ} (hB : 0 ≤ B) (i : Cutoff), i.ε * (2 * (φ.radius + 3)) < 1 →
      1 ≤ i.length → (coupling i.strength i.ε + r ^ 2 * |counterterm|)^2 ≤ H/i.length →
      ∀ (hr : 0 < r), r ≤ i.ε → 2 * (α * r ^ 2) ≤ 1 →
      ∀ {a : RealAxis.HeatSymbol} {d : Kinetic} (p : Ω × ℝ → Medium a d (r^2) δ),
      (∀ ω, (p ω).Transfer r κ) → ∀ {T : Type} [MeasurableSpace T]
      {Y : Ω × ℝ → T} {F : T → Test}, Measurable Y → Measurable (joint F) →
      let U := clampedScreeningInitial hB i.strength i.ε counterterm (Resampling.field φ W i)
        (Resampling.field_measurable φ W i)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      (∀ ω, F (Y ω) = raw ht (U.operator ω * (p ω).step.R * U.operator ω)) →
      ∀ k, Moments (normalProduct P : Measure (Ω × ℝ)) Y F r i.length C k := by
  obtain ⟨D,A,hD,hA,htail⟩ := quadratic_tail φ hδ hα hκ
  let γ := 2*κ/3
  have hγ : 0 < γ := by unfold γ; positivity
  have hpos : 0 < loss γ := by unfold loss; positivity
  let J := D*H*loss γ
  have hj : 0 < J := by unfold J; positivity
  refine ⟨(1+A*Real.exp 1)^2 * J * 2,by positivity,?_⟩
  intro Ω _ P W B r counterterm hB i hclear hl hsize hr hrε ht₃ a d p hp T _ Y F hy hf U ht he k x y n hn
  have hm' : Measurable (joint (F ∘ Y)) :=
    hf.comp (measurable_fst.prodMk (hy.comp measurable_snd))
  have hF : Measurable (envelopeAt F Y r x y) :=
    (measurable_physicalKernelScaleEnvelope hr _ hm').comp (measurable_const.prodMk measurable_id)
  refine power_estimate hF hj hA hl (fun u hu => ?_) hn k
  refine (measure_mono ?_).trans (htail W (counterterm:=counterterm) hB i hclear hr hrε ht₃ p hp x y u hu)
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
