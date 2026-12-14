import FixedMass.PhysicalContinuationTails
import FixedMass.ScreeningPhysicalPatchForms
import FixedMass.ScreeningComparisonGeometry

/-! A failure of the actual activation bound gives the rare-event
cost and a normalized Rayleigh test in the literal Dirichlet cube. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem nonempty_unitTorusRayleighTest_closedBall (x : UnitTorus) {b : ℝ} (hb : 0 < b) :
    Nonempty (unitTorusRayleighTest (Metric.closedBall x b)) := by
  obtain ⟨D,_,hCut⟩ := exists_screeningComparisonCutoffs
  obtain ⟨χ⟩ := hCut x hb (le_refl b)
  let F := χ.cutoff
  let p := unitTorusSmoothGraph F χ.cutoff_smooth
  have hSupp : tsupport (F : UnitTorus → ℂ) ⊆ Metric.closedBall x b :=
    closure_minimal (fun y hy ↦ by
      by_contra hn
      exact hy (χ.cutoff_zero y hn)) Metric.isClosed_closedBall
  have hp : p ∈ unitTorusH10 (Metric.closedBall x b) := subset_closure ⟨F,χ.cutoff_smooth,hSupp,rfl⟩
  have hp₀ : p.1 ≠ 0 := by
    intro h
    have hF : ⇑(torusInitialDataL2 F) =ᵐ[(volume : Measure UnitTorus)] F := ContinuousMap.coeFn_toLp ..
    change torusInitialDataL2 F = 0 at h
    rw [h] at hF
    have hAe := hF.symm.trans (Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus))
    have hZero : (F : UnitTorus → ℂ) = 0 :=
      (Continuous.ae_eq_iff_eq (volume : Measure UnitTorus) F.continuous continuous_const).1 hAe
    have hOne := χ.cutoff_one x (Metric.mem_closedBall_self (show 0 ≤ b/(8*Real.pi) by positivity))
    exact one_ne_zero ((show F x = 1 from hOne).symm.trans (congrFun hZero x))
  let c : ℂ := (‖p.1‖⁻¹ : ℝ)
  refine ⟨⟨c • p,unitTorusH10_smul_mem c hp,?_⟩⟩
  change ‖c • p.1‖ = 1
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp₀)]

theorem exists_physicalRayleigh_test_of_screeningEnergy_lt
    {Ω : Type*} [MeasurableSpace Ω] {m : ℝ} (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (ω : Ω) (x : UnitTorus)
    (hWidth : 0 < q.width) (hDelta : 0 < q.delta)
    (h : screeningEnergy m hm q U ω x < 5*q.delta) :
    ∃ p : unitTorusRayleighTest (Metric.closedBall x (q.width/2)),
      q.radius^2*graphScreenedEnergy m (q.radius^2) hm (pow_pos q.radius_pos 2) (U.operator ω) p.1 ≤ 6*q.delta := by
  letI := nonempty_unitTorusRayleighTest_closedBall x (half_pos hWidth)
  obtain ⟨p,hp⟩ := exists_lt_of_ciInf_lt (f := fun p : unitTorusRayleighTest (Metric.closedBall x (q.width/2)) ↦
    q.radius^2*graphScreenedEnergy m (q.radius^2) hm (pow_pos q.radius_pos 2) (U.operator ω) p.1) h
  exact ⟨p,hp.le.trans (by linarith only [hDelta])⟩

theorem rareActivation_exponential_rate_of_failure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    {strength ν t₀ : ℝ} (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) (ht₀ : t₀ ≤ 1)
    (L t : ℕ → ℝ) (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop (𝓝 t₀))
    (ht₁ : ∀ᶠ n in atTop, t n ≤ 1) (E : ∀ n, Set (Ω n))
    (hFail : ∀ᶠ n in atTop, (1/2)*Real.exp (-(ldBudget strength ν (t n)*L n)) ≤ (μ n).real (E n)) :
    ∀ a > ldBudget strength ν t₀, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-(a*L n))) ≤ μ n (E n) := by
  let J (s : ℝ) := (1-ν)*(16*Real.pi^2/(3*strength^2)-8*s/3)
  have hJ (s : ℝ) (hs : s ≤ 1) : ldBudget strength ν s = J s := by
    rw [ldBudget,energy_rate hstrength hcrit hs]
  have hIJ : Tendsto (fun n ↦ ldBudget strength ν (t n)) atTop (𝓝 (ldBudget strength ν t₀)) := by
    have hC : Continuous J := by dsimp only [J]; fun_prop
    rw [hJ t₀ ht₀]
    refine ((hC.continuousAt.tendsto).comp ht).congr' (ht₁.mono fun n hn ↦ (hJ (t n) hn).symm)
  intro a ha
  let b := (a-ldBudget strength ν t₀)/2
  have hb : 0 < b := half_pos (sub_pos.mpr ha)
  have hB : ldBudget strength ν t₀ < a-b := by dsimp only [b]; linarith only [ha]
  filter_upwards [hFail,hIJ.eventually (Iio_mem_nhds hB),
      hL (eventually_ge_atTop (max 0 (Real.log 2/b)))] with n hn hi hLn
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  refine (le_trans ?_ hn)
  have hNonneg : 0 ≤ L n := (le_max_left _ _).trans hLn
  have hBig : Real.log 2 ≤ b*L n := by
    have h := (div_le_iff₀ hb).1 ((le_max_right _ _).trans hLn)
    simpa only [mul_comm] using h
  rw [show (1/2:ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num),one_div],← Real.exp_add,Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_right hi.le hNonneg
  nlinarith only [h,hBig]

theorem tendsto_scaleFraction_zero_of_positive_microscopic_ratio
    (ε r : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n) {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hL : Tendsto (fun n ↦ logCutoff (ε n)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ ε n/r n) atTop (𝓝 s)) :
    Tendsto (fun n ↦ scaleFraction (ε n) c (r n)) atTop (𝓝 0) := by
  have h := (hRatio.const_mul c).inv₀ (mul_ne_zero hc.ne' hs.ne')
  have hDiv : Tendsto (fun n ↦ r n/(c*ε n)) atTop (𝓝 ((c*s)⁻¹)) := by
    refine h.congr fun n ↦ ?_
    field_simp [hc.ne',(hε n).ne',(hr n).ne']
  have hLog := (Real.continuousAt_log (inv_ne_zero (mul_ne_zero hc.ne' hs.ne'))).tendsto.comp hDiv
  have hInv := tendsto_inv_atTop_zero.comp hL
  have hSmall := hLog.mul hInv
  rw [mul_zero] at hSmall
  have hMin := (tendsto_const_nhds (x := (1:ℝ))).min hSmall
  simpa only [scaleFraction,div_eq_mul_inv,min_eq_right zero_le_one] using hMin

end FixedMass
