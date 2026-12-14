import FixedMass.PhysicalJumpLocalException
import FixedMass.ScreeningPrefixLaw

/-! On a fixed zoomed window, every fixed-index ordinary screening
increment can be excluded at any rate below the activation cost. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem eventually_physical_lastJump_exclusion_rate {A C a d J : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (ha : 0 < a) (hJ : J < d) :
    ∀ᶠ L : ℝ in atTop,
      ENNReal.ofReal C *
        (ENNReal.ofReal (A*L^2)*ENNReal.ofReal (Real.exp (-(d*L)))+
          ENNReal.ofReal (Real.exp (-(a*L^2)))) ≤ ENNReal.ofReal (Real.exp (-(J*L))) := by
  have hFirst := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (d-J) (sub_pos.mpr hJ)).const_mul (C*A)
  have hF : ∀ᶠ L : ℝ in atTop, (C*A)*(L^2*Real.exp (-(d-J)*L)) ≤ 1/2 := by
    rw [mul_zero] at hFirst
    refine (hFirst.eventually (Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).mono fun L hL ↦ ?_
    simpa only [Real.rpow_two,neg_mul] using hL.le
  have hSecond := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (show -a < 0 by linarith only [ha]))).const_mul C
  have hS : ∀ᶠ L : ℝ in atTop, C*Real.exp (-a*L) ≤ 1/2 := by
    rw [mul_zero] at hSecond
    exact hSecond.eventually_le_const (by norm_num)
  filter_upwards [hF,hS,eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((J+a)/a)] with L hF' hS' hL hLa
  rw [← ENNReal.ofReal_mul (show 0 ≤ A*L^2 by positivity),
    ← ENNReal.ofReal_add (by positivity) (Real.exp_nonneg _),← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  have hQuad : Real.exp (-(a*L^2)+J*L) ≤ Real.exp (-a*L) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).1 hLa) (zero_le_one.trans hL)
    nlinarith only [h]
  have hSum : (C*A)*(L^2*Real.exp (-(d-J)*L))+C*Real.exp (-(a*L^2)+J*L) ≤ 1 := by
    have h := (mul_le_mul_of_nonneg_left hQuad hC).trans hS'
    linarith only [hF',h]
  calc
    _ = ((C*A)*(L^2*Real.exp (-(d-J)*L))+C*Real.exp (-(a*L^2)+J*L))*Real.exp (-(J*L)) := by
      rw [add_mul,show (C*A)*(L^2*Real.exp (-(d-J)*L))*Real.exp (-(J*L)) =
        (C*A)*L^2*(Real.exp (-(d-J)*L)*Real.exp (-(J*L))) by ring,
        show C*Real.exp (-(a*L^2)+J*L)*Real.exp (-(J*L)) =
          C*(Real.exp (-(a*L^2)+J*L)*Real.exp (-(J*L))) by ring,
        ← Real.exp_add,← Real.exp_add,
        show -(d-J)*L+ -(J*L) = -(d*L) by ring,add_neg_cancel_right]
      ring
    _ ≤ _ := mul_le_of_le_one_left (Real.exp_nonneg _) hSum

set_option maxHeartbeats 1300000 in
theorem eventually_exists_physicalOrdinaryRareWindow_exclusion
    {m B η M d J : ℝ} (hm : 0 < m) (hB : 16 ≤ B) (hη : 0 < η) (hM : 0 ≤ M) (hJ : J < d) :
    ∀ᶠ L : ℝ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {n N : ℕ} (h : n+1 ≤ N) (q : Fin N → ScreeningRadius)
      {Bclamp ε r : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r)
      (strength counterterm : ℝ) (o : UnitTorus),
      let u := q ∘ Fin.castLE h
      let Q := u (Fin.last n)
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ₀ := physicalScreeningProductLaw P L (u ∘ Fin.castSucc)
      let U₀ := physicalScreeningOnProduct m hm U (u ∘ Fin.castSucc)
      Q.width = B*Q.radius → Q.width ≤ 8 → 0 < Q.delta →
      Q.radius/2 ≤ 1 → η*r ≤ Q.radius →
      μ₀ {p | screeningEnergy m hm Q U₀ p 0 < 5*Q.delta} ≤ ENNReal.ofReal (Real.exp (-(d*L))) →
      ∃ E, MeasurableSet E ∧
        (∀ p ∉ E, ∀ y ∈ Metric.closedBall o (M*r),
          physicalScreeningLastJump m hm U u (screeningPrefixView h p) y = 0) ∧
        physicalScreeningProductLaw P L q E ≤ ENNReal.ofReal (Real.exp (-(J*L))) := by
  let C := (22*max (1/2) (M/η))^4
  let A := (2*(1+2*B))^4
  let a := (B/8)^4
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have ha : 0 < a := by
    dsimp only [a]
    exact pow_pos (div_pos (by linarith only [hB]) (by norm_num)) _
  filter_upwards [eventually_physical_lastJump_exclusion_rate hA hC ha hJ] with L hRate
  intro Ω _ P _ φ W n N h q Bclamp ε r hBclamp hε hr strength counterterm o
    u Q U μ₀ U₀ hWidth hSmall hDelta hHalf hScale hRare
  let R := max (Q.radius/2) (M*r)
  have hR : Q.radius/2 ≤ R := le_max_left _ _
  obtain ⟨E,hE,hZero,hMeasure⟩ := exists_physicalLastJump_local_exception φ W hm hBclamp hB hε
    strength counterterm L u o (ENNReal.ofReal (Real.exp (-(d*L)))) hWidth hSmall hDelta hHalf hR hRare
  let g := screeningPrefixView (Ω := Ω) h
  have hg := measurePreserving_screeningPrefixView P L h q
  have hRatio : R/Q.radius ≤ max (1/2) (M/η) := by
    apply (div_le_iff₀ Q.radius_pos).2
    change max (Q.radius/2) (M*r) ≤ _
    apply max_le
    · refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) Q.radius_pos.le)
      ring
    · have hComp := mul_le_mul_of_nonneg_left hScale (div_nonneg hM hη.le)
      refine ((le_of_eq ?_).trans hComp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) Q.radius_pos.le)
      field_simp [hη.ne'] <;> ring
  have hR₀ : 0 ≤ R := (div_nonneg Q.radius_pos.le (by norm_num)).trans hR
  have hCoeff : (22*(R/Q.radius))^4 ≤ C :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) (div_nonneg hR₀ Q.radius_pos.le))
      (mul_le_mul_of_nonneg_left hRatio (by norm_num)) 4
  refine ⟨g ⁻¹' E,hE.preimage hg.measurable,?_,?_⟩
  · intro p hp y hy
    exact hZero (g p) hp y (Metric.closedBall_subset_closedBall (le_max_right _ _) hy)
  · change physicalScreeningProductLaw P L q (g ⁻¹' E) ≤ _
    rw [hg.measure_preimage hE.nullMeasurableSet]
    exact (hMeasure.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal hCoeff) _)).trans hRate

end FixedMass
