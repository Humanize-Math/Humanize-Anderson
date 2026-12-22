import Critical.ContactSeedBound
import PaperAlignment.ShapeQuadratic

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Scan Function
open TwoLoop.Return.FinitePart
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance segStartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1800000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {n : ℕ}

local instance segStartSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

variable {α J : ℝ} {W φ}


theorem segment_clip_smaller (φ χ : UnitTorusMollifier)
    {B α : ℝ} (hB : 0 < B) (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε strength : ℝ} (_hε : 0 < ε),
      ε < 1 → 0 < strength → ε*(2*((segment φ χ t₀ ht₀).radius+3)) < 1 → ∀ {r : ℝ} (hr : 0 < r), r ≤ ε → 2*(α*r^2) ≤ 1 →
      ∀ (x y : UnitTorus) (p : ℕ), 0 < p →
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let Y (ω : Ω) := physicalHeatSmoothedKernel ht
        (torusMultiplication (clampedPotential B strength ε ((segment φ χ t₀ ht₀).sample W ε ω) -
          rawPotential strength ε ((segment φ χ t₀ ht₀).sample W ε ω))) (x,y)
      eLpNorm Y p P ≤ ENNReal.ofReal
        (C*r⁻¹^6*(coupling strength ε)^2*p*Real.exp (-(2*(dist x y/r)))) := by
  classical
  obtain ⟨D,hD,hMultiplier⟩ := exists_weighted_physicalHeatMultiplier_le hα (show (0 : ℝ) < 2 by norm_num)
  obtain ⟨A,hA,hTail⟩ := exists_microscopicNoise_exponentialEnvelope_tail (show (0 : ℝ) < 1 by norm_num) (by norm_num : (0:ℝ) ≤ 1)
  obtain ⟨Lip,hLip,hLipBound⟩ := segment_lip φ χ
  let M := 66 * physicalNoiseScale (segment φ χ 0 ⟨le_rfl,zero_le_one⟩).radius (segment φ χ 0 ⟨le_rfl,zero_le_one⟩).bound Lip
  have hφB := (abs_nonneg ((segment φ χ 0 ⟨le_rfl,zero_le_one⟩).φ 0)).trans ((segment φ χ 0 ⟨le_rfl,zero_le_one⟩).bounded 0)
  have hM : 0 < M := mul_pos (by norm_num) (physicalNoiseScale_pos (segment φ χ 0 ⟨le_rfl,zero_le_one⟩).radius_nonneg hφB hLip)
  let E := 1 + D*M^2/B
  have hE : 0 < E := by dsimp only [E]; positivity
  let C := (1+(1+A)*Real.exp 1)^2*E*2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro t₀ ht₀ Ω _ P _ W ε strength hε hε₁ hStrength hClear r hr hrε hTime x y p hp ht Y
  have hφB : 0 ≤ (segment φ χ t₀ ht₀).bound := hφB
  have hLipBound := hLipBound ht₀
  have hr₁ := hrε.trans hε₁.le
  let g := coupling strength ε
  have hg : 0 < g := div_pos hStrength (Real.sqrt_pos.mpr (logCutoff_pos hε hε₁))
  let ξ (z : UnitTorus) (ω : Ω) := ((segment φ χ t₀ ht₀).sample W ε ω z).re
  let V (ω : Ω) := clampedPotential B strength ε ((segment φ χ t₀ ht₀).sample W ε ω) - rawPotential strength ε ((segment φ χ t₀ ht₀).sample W ε ω)
  have hξCont (ω : Ω) : Continuous (fun z ↦ ξ z ω) :=
    Complex.continuous_re.comp ((segment φ χ t₀ ht₀).sample W ε ω).continuous
  have hξTest (z : UnitTorus) : ξ z =ᵐ[P] W.evaluate (microscopicNoiseTest hε (segment φ χ t₀ ht₀).radius_nonneg
      (segment φ χ t₀ ht₀).smooth.continuous.measurable (segment φ χ t₀ ht₀).support (segment φ χ t₀ ht₀).bounded z) := by
    filter_upwards [(segment φ χ t₀ ht₀).sample_ae W hε z] with ω hω
    simpa only [ξ,Complex.ofReal_re] using congrArg Complex.re hω
  have hMeas : Measurable Y := by
    let b (q : Ω × UnitTorus) := ((segment φ χ t₀ ht₀).sample W ε q.1,q.2)
    have hb : Measurable b := (((segment φ χ t₀ ht₀).measurable_sample W ε).comp measurable_fst).prodMk measurable_snd
    have hEval : Continuous (fun q : C(UnitTorus, ℂ) × UnitTorus ↦ q.1 q.2) := continuous_eval
    have hξm : Measurable (fun q : Ω × UnitTorus ↦ ξ q.2 q.1) :=
      Complex.continuous_re.measurable.comp (hEval.measurable.comp hb)
    let X (q : Ω × UnitTorus) : ℂ := (unitHeatNoiseTest ht x y q.2 : ℂ) * V q.1 q.2
    have hV : Measurable (fun q : Ω × UnitTorus ↦ V q.1 q.2) := by
      change Measurable (fun q : Ω × UnitTorus ↦
        (initialClampedValue (segment φ χ t₀ ht₀) W B strength ε q.1 q.2 : ℂ) - (g*ξ q.2 q.1 : ℝ))
      exact (Complex.continuous_ofReal.measurable.comp (measurable_initialClampedValue (segment φ χ t₀ ht₀) W B strength ε)).sub
        (Complex.continuous_ofReal.measurable.comp (hξm.const_mul g))
    have hH : Measurable (fun q : Ω × UnitTorus ↦ (unitHeatNoiseTest ht x y q.2 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp ((unitHeatNoiseTest ht x y).continuous.measurable.comp measurable_snd)
    have hXm : Measurable X := hH.mul hV
    have hEq : Y = fun ω ↦ ∫ z, X (ω,z) := funext fun ω ↦ physicalHeatSmoothedKernel_mul_eq_integral ht (V ω) x y
    rw [hEq]
    exact hXm.stronglyMeasurable.integral_prod_right'.measurable
  let η := 2*(dist x y/r)
  let K := Real.sqrt E*r⁻¹^3*g*Real.exp (-(η/2))
  have hK : 0 < K := by dsimp only [K]; positivity
  have hK₂ : K^2 = E*r⁻¹^6*g^2*Real.exp (-η) := by
    simp only [K,mul_pow,Real.sq_sqrt hE.le,← pow_mul]
    rw [pow_two (Real.exp (-(η/2))),← Real.exp_add,show -(η/2)+ -(η/2) = -η by ring]
  have hP (u : ℝ) (hu : 1 ≤ u) : P {ω | K^2*u^2 < ‖Y ω‖} ≤ ENNReal.ofReal ((1+A)*Real.exp (-(u^2))) := by
    let Bad := {ω | ∃ z, (M/ε^2*u)*Real.exp (1*(dist z y/r)) < |ξ z ω|}
    have hBad : P Bad ≤ ENNReal.ofReal (A*Real.exp (-(u^2))) := by
      have h := hTail hε (segment φ χ t₀ ht₀).radius_nonneg hφB hLip hClear hr (by simpa using hrε) y W (segment φ χ t₀ ht₀).smooth.continuous.measurable
        (segment φ χ t₀ ht₀).support (segment φ χ t₀ ht₀).bounded hLipBound ξ hξCont hξTest u hu
      have hId : 66*(physicalNoiseScale (segment φ χ t₀ ht₀).radius (segment φ χ t₀ ht₀).bound Lip/ε^2) = M/ε^2 := by
        change 66*(physicalNoiseScale (segment φ χ 0 ⟨le_rfl,zero_le_one⟩).radius (segment φ χ 0 ⟨le_rfl,zero_le_one⟩).bound Lip/ε^2) = M/ε^2
        dsimp only [M]
        ring
      simpa only [hId,Bad] using h
    refine ((measure_mono (t := Bad) ?_).trans hBad).trans ?_
    · intro ω hω
      by_contra hb
      have hU : 0 ≤ u := zero_le_one.trans hu
      let a := (g*(M/ε^2*u))^2/(B/ε^2)
      have ha : 0 ≤ a := by dsimp only [a]; positivity
      have hLocal (z : UnitTorus) : ‖V ω z‖ ≤ a*Real.exp (2*(dist z y/r)) := by
        have hξ (z : UnitTorus) : |ξ z ω| ≤ M/ε^2*u*Real.exp (1*(dist z y/r)) :=
          le_of_not_gt (fun hz ↦ hb ⟨z,hz⟩)
        refine (norm_clampedPotential_sub_raw_le hB hε strength ((segment φ χ t₀ ht₀).sample W ε ω) z).trans ?_
        change (g*ξ z ω)^2/(B/ε^2) ≤ _
        rw [← sq_abs,abs_mul,abs_of_nonneg hg.le]
        refine (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg hg.le (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hξ z) hg.le) 2) (by positivity)).trans_eq ?_
        rw [show g*(M/ε^2*u*Real.exp (1*(dist z y/r))) =
          (g*(M/ε^2*u))*Real.exp (dist z y/r) by ring,mul_pow,pow_two (Real.exp _),← Real.exp_add]
        dsimp only [a]
        rw [show dist z y/r+dist z y/r = 2*(dist z y/r) by ring]
        ring
      have hVal := hMultiplier hr hr₁ hTime (V ω) x y ha hLocal
      change r^4*‖Y ω‖ ≤ _ at hVal
      have hCalc : r^2*(D*a) ≤ (D*M^2/B)*g^2*u^2 := by
        refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hrε 2)
          (mul_nonneg hD ha)).trans_eq ?_
        dsimp only [a]
        field_simp [hB.ne',hε.ne']
        ring
      have hVal' : r^6*‖Y ω‖ ≤ E*g^2*u^2*Real.exp (-η) := by
        have hScale : r^6*‖Y ω‖ = r^2*(r^4*‖Y ω‖) := by ring
        rw [hScale]
        refine (mul_le_mul_of_nonneg_left hVal (sq_nonneg r)).trans ?_
        rw [← mul_assoc]
        refine (mul_le_mul_of_nonneg_right hCalc (Real.exp_nonneg _)).trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg g))
            (sq_nonneg u)) (Real.exp_nonneg _)
      change K^2*u^2 < ‖Y ω‖ at hω
      have hLt := mul_lt_mul_of_pos_left hω (pow_pos hr 6)
      rw [hK₂,show r^6*(E*r⁻¹^6*g^2*Real.exp (-η)*u^2) = E*g^2*u^2*Real.exp (-η) by
        rw [inv_pow]; field_simp [hr.ne']; ring] at hLt
      exact (not_lt_of_ge hVal') hLt
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_nonneg _))
  refine (eLpNorm_le_of_square_envelope_tail P hMeas hK (le_add_of_nonneg_right hA) hP hp).trans_eq ?_
  rw [hK₂]
  congr 1
  dsimp only [C,η,g]
  ring

theorem segment_raw_bound (φ χ : UnitTorusMollifier) (hα : 0 < α) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      (i : Cutoff) {r : ℝ} (hr : 0 < r), α*r^2 ≤ 1 → ∀ u,
      eLpNorm (rawEntry i (mul_pos hα (sq_pos_of_pos hr)) u ∘ Resampling.field (segment φ χ t₀ ht₀) W i) n
        (normalProduct P : Measure (Ω × ℝ)) ≤
        ENNReal.ofReal (A*r⁻¹^6*coupling i.strength i.ε) := by
  obtain ⟨G,hG,hGauss⟩ := exists_eLpNorm_rescaled_heat_microscopicNoise_le
  let A := G*Real.sqrt (2*n)*α⁻¹^3
  refine ⟨A,by unfold A; positivity,?_⟩
  rintro t₀ ht₀ Ω _ P W i r hr ht₁ ⟨u,v⟩
  have hε := i.positive
  let g := coupling i.strength i.ε
  have hg : 0 < g := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  let t := α*r^2
  have ht : 0 < t := mul_pos hα (sq_pos_of_pos hr)
  let Y := rawEntry i ht (u,v) ∘ (segment φ χ t₀ ht₀).sample W i.ε
  rw [resampled_norm W (segment φ χ t₀ ht₀) i (raw_meas i _ _)]
  have hRaw (ω : Ω) : (Y ω).re = (physicalHeatSmoothedKernel ht
      (torusMultiplication ((g : ℂ) • (segment φ χ t₀ ht₀).sample W i.ε ω)) (u,v)).re := by
    dsimp only [Y,g,Function.comp_apply,rawEntry]
    rw [(segment φ χ t₀ ht₀).rawPotential_sample_eq_smul W i.strength i.ε ω]
  have hReal (ω : Ω) : ((Y ω).re : ℂ) = Y ω :=
    physicalHeatSmoothedKernel_rawPotential_re_eq ht i.strength i.ε ((segment φ χ t₀ ht₀).sample W i.ε ω) u v
  change eLpNorm Y n (P : Measure Ω) ≤ _
  have h := hGauss W (segment φ χ t₀ ht₀) hε ht ht₁ g (u) (v) n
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

theorem segment_clip_bound (φ χ : UnitTorusMollifier) (hB : 0 < B) (hα : 0 < α) (hn : 0 < n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      (i : Cutoff), i.ε*(2*((segment φ χ t₀ ht₀).radius+3)) < 1 → ∀ {r : ℝ} (hr : 0 < r), r ≤ i.ε →
      2*(α*r^2) ≤ 1 → ∀ u,
      eLpNorm (clipEntry i (mul_pos hα (sq_pos_of_pos hr)) u B ∘ Resampling.field (segment φ χ t₀ ht₀) W i) n
        (normalProduct P : Measure (Ω × ℝ)) ≤
        ENNReal.ofReal (D*r⁻¹^6*(coupling i.strength i.ε)^2) := by
  obtain ⟨D,hD,h⟩ := segment_clip_smaller φ χ hB hα
  refine ⟨D*n,by positivity,?_⟩
  rintro t₀ ht₀ Ω _ P W i hclear r hr hrε ht ⟨x,y⟩
  rw [resampled_norm W (segment φ χ t₀ ht₀) i (clip_meas i _ _ B)]
  refine (h ht₀ W i.positive i.small i.coupling_pos hclear hr hrε ht x y n hn).trans
    (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (by norm_num) (div_nonneg dist_nonneg hr.le))))).trans_eq ?_
  ring

theorem segment_quad_bound (φ χ : UnitTorusMollifier) (m : Method q.setup) (J : ℝ) (hα : 0 < α)
    (hn : 0 < n) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      {scope : Course (Space Ω) m → Prop} (v : Visit (law P : Measure (Space Ω)) scope)
      {L B c : ℝ}, v.p.Born W (segment φ χ t₀ ht₀) L B c →
      let i := v.p.i
      let g := coupling i.strength i.ε
      let r := Real.exp (start v)
      let ht := mul_pos hα (sq_pos_of_pos (Real.exp_pos (start v)))
      i.ε * (2*((segment φ χ t₀ ht₀).radius+3)) < 1 → 2*Real.pi*r ≤ 1 → 2*(α*r^2) ≤ 1 →
      g ≤ 1 → |c-1| < J*g^2/i.ε^2 → ∀ u,
      eLpNorm (fun z => physicalHeatSmoothedKernel ht (first v z) u) n (supply P) ≤
        ENNReal.ofReal (Q*r⁻¹^6*g^2) := by
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  obtain ⟨κ,hκ⟩ := Mass.slope hd
  obtain ⟨D,A,hD,hA,h⟩ := segment_quadratic_tail φ χ hd hα hκ.1
  let C := (1+A*Real.exp 1)^2 * D * (1+|J|)^2 * (2*n)
  refine ⟨C,by unfold C; positivity,?_⟩
  rintro t₀ ht₀ Ω _ P W s v L B c hc i g r ht hclear hπ ht' hg' hm ⟨x,y⟩
  have hr : 0 < r := Real.exp_pos _
  have hg : 0 < g := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have he := (start_small hc).1
  have hu : r ≤ 1 := he.trans i.small.le
  let p := (full v).medium hc.origin (Nat.zero_le _) (start_region v)
  have ha : g+r^2*|c-1| ≤ (1+|J|)*g := by
    have hh := (lt_div_iff₀ (sq_pos_of_pos i.positive)).mp hm
    have hb : r^2*|c-1| ≤ |c-1| * i.ε^2 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le he 2) (abs_nonneg _)
    rw [add_mul,one_mul]
    exact add_le_add le_rfl (hb.trans (hh.le.trans (mul_le_mul (le_abs_self _)
      (by rw [sq]; exact mul_le_of_le_one_right hg.le hg') (sq_nonneg _) (abs_nonneg _))))
  let M := D*(1+|J|)^2*r⁻¹^6*g^2
  have hM : 0 < M := by unfold M; positivity
  refine (eLpNorm_le_of_square_envelope_tail (supply P) (first_meas hc.origin ht (x,y))
    (Real.sqrt_pos.mpr hM) hA ?_ hn).trans_eq ?_
  · intro u hu'
    refine (measure_mono ?_).trans (h ht₀ (Seed.copy W 0) (counterterm := c-1)
      hc.origin.start.hb.le i hclear hr he ht' p (transfer hc.origin hκ hu hπ) x y u hu')
    intro z hz
    change (Real.sqrt M)^2*u^2 < ‖physicalHeatSmoothedKernel ht (first v z) (x,y)‖ at hz
    rw [Real.sq_sqrt hM.le,first_eq hc z] at hz
    dsimp only
    rw [Set.mem_setOf,clampedScreeningInitial_operator_eq]
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hz (pow_pos hr 6))
    have h₀ : Real.exp (-((2*κ/3)*(dist x y/r))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg
        (div_nonneg (mul_nonneg (by norm_num) hκ.1.le) (by norm_num)) (div_nonneg dist_nonneg hr.le)))
    refine (mul_le_of_le_one_right (by positivity) h₀).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) ha 2) hD.le) (sq_nonneg u)).trans_eq ?_)
    unfold M
    rw [inv_pow]
    field_simp
    ring
  · rw [Real.sq_sqrt hM.le]
    congr 1
    unfold C M
    ring

end Critical.Shield.Alarm.OffBall.Source.Boot
