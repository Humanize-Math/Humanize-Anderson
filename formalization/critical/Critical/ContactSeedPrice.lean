import Critical.ContactSeedNoise

/-! A Gaussian slot is of first order, whereas the error from
clipping is of second order uniformly on the initial radius range. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Scan
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {n : ℕ}

variable {α : ℝ}

theorem raw_bound (φ : UnitTorusMollifier) (hα : 0 < α) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      (i : Cutoff) {r : ℝ} (hr : 0 < r), α*r^2 ≤ 1 → ∀ u,
      eLpNorm (rawEntry i (mul_pos hα (sq_pos_of_pos hr)) u ∘ Resampling.field φ W i) n
        (normalProduct P : Measure (Ω × ℝ)) ≤
        ENNReal.ofReal (A*r⁻¹^6*coupling i.strength i.ε) := by
  obtain ⟨G,hG,hGauss⟩ := exists_eLpNorm_rescaled_heat_microscopicNoise_le
  let A := G*Real.sqrt (2*n)*α⁻¹^3
  refine ⟨A,by unfold A; positivity,?_⟩
  rintro Ω _ P W i r hr ht₁ ⟨u,v⟩
  have hε := i.positive
  let g := coupling i.strength i.ε
  have hg : 0 < g := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  let t := α*r^2
  have ht : 0 < t := mul_pos hα (sq_pos_of_pos hr)
  let Y := rawEntry i ht (u,v) ∘ φ.sample W i.ε
  rw [resampled_norm W φ i (raw_meas i _ _)]
  have hRaw (ω : Ω) : (Y ω).re = (physicalHeatSmoothedKernel ht
      (torusMultiplication ((g : ℂ) • φ.sample W i.ε ω)) (u,v)).re := by
    dsimp only [Y,g,Function.comp_apply,rawEntry]
    rw [φ.rawPotential_sample_eq_smul W i.strength i.ε ω]
  have hReal (ω : Ω) : ((Y ω).re : ℂ) = Y ω :=
    physicalHeatSmoothedKernel_rawPotential_re_eq ht i.strength i.ε (φ.sample W i.ε ω) u v
  change eLpNorm Y n (P : Measure Ω) ≤ _
  have h := hGauss W φ hε ht ht₁ g (u) (v) n
  simp_rw [← hRaw] at h
  have hNorm : eLpNorm Y n (P : Measure Ω) = eLpNorm (fun ω ↦ (Y ω).re) n (P : Measure Ω) := by
    refine eLpNorm_congr_norm_ae (.of_forall fun ω ↦ ?_)
    exact (congrArg (fun z : ℂ ↦ ‖z‖) (hReal ω)).symm.trans (Complex.norm_real _)
  have hScale : (fun ω ↦ t^3*(Y ω).re) = (t^3 : ℝ) • (fun ω ↦ (Y ω).re) := rfl
  change eLpNorm (fun ω ↦ t^3*(Y ω).re) n (P : Measure Ω) ≤ _ at h
  rw [hScale,eLpNorm_const_smul,← ofReal_norm_eq_enorm,Real.norm_of_nonneg (pow_nonneg ht.le 3)] at h
  have hExp : Real.exp (-(dist (u) (v)^2)/(32*t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have h' := (mul_le_mul_of_nonneg_left h (bot_le : 0 ≤ ENNReal.ofReal (t⁻¹^3))).trans
    (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right (by positivity : 0 ≤ G*Real.sqrt (2*n) * |g|) hExp)) bot_le)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← mul_pow,inv_mul_cancel₀ ht.ne',one_pow,ENNReal.ofReal_one,one_mul] at h'
  rw [hNorm]
  refine h'.trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),abs_of_nonneg hg.le]
  congr 1
  dsimp only [A,t]
  rw [mul_inv,mul_pow,← inv_pow,← pow_mul]
  ring

theorem clip_bound (φ : UnitTorusMollifier) (hB : 0 < B) (hα : 0 < α) (hn : 0 < n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      (i : Cutoff), i.ε*(2*(φ.radius+3)) < 1 → ∀ {r : ℝ} (hr : 0 < r), r ≤ i.ε →
      2*(α*r^2) ≤ 1 → ∀ u,
      eLpNorm (clipEntry i (mul_pos hα (sq_pos_of_pos hr)) u B ∘ Resampling.field φ W i) n
        (normalProduct P : Measure (Ω × ℝ)) ≤
        ENNReal.ofReal (D*r⁻¹^6*(coupling i.strength i.ε)^2) := by
  obtain ⟨D,hD,h⟩ := clip_smaller φ hB hα
  refine ⟨D*n,by positivity,?_⟩
  rintro Ω _ P W i hclear r hr hrε ht ⟨x,y⟩
  rw [resampled_norm W φ i (clip_meas i _ _ B)]
  refine (h W i.positive i.small i.coupling_pos hclear hr hrε ht x y n hn).trans
    (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (by norm_num) (div_nonneg dist_nonneg hr.le))))).trans_eq ?_
  ring

end Critical.Shield.Alarm.OffBall.Source.Boot
