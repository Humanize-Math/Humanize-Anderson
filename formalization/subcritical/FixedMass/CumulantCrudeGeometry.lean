import FixedMass.CumulantWeightedTransport
import FixedMass.PhysicalExponentialTailIntegral

/-! Weighted integration of a bounded relative cumulant with exponential
decay at large diameter, v9, §4.1. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem one_add_pow_le_scaled_exp {a q : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (p : ℕ) :
    (1 + q) ^ p ≤ (1 + ((p : ℝ) + 1) / a) ^ p * Real.exp (a * q) := by
  let D := 1 + ((p : ℝ) + 1) / a
  have hD₁ : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hD : 0 < D := zero_lt_one.trans_le hD₁
  have hbound : 1 + q ≤ D * Real.exp (q / D) := by
    calc
      _ ≤ D + q := add_le_add_right hD₁ _
      _ = D * (q / D + 1) := by field_simp [hD.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hD.le
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + q) hbound p
  rw [mul_pow, ← Real.exp_nat_mul] at hpow
  refine hpow.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have hPa : (p : ℝ) ≤ a * D := by
    have hid : a * D = a + (p : ℝ) + 1 := by
      dsimp [D]
      field_simp [ha.ne']
      ring
    rw [hid]
    linarith
  rw [← mul_div_assoc, div_le_iff₀ hD]
  nlinarith only [mul_le_mul_of_nonneg_right hPa hq]

theorem exists_integral_unitTorus_radial_exp_le {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r → (∫ x : UnitTorus, Real.exp (-(γ * (dist x 0 / r)))) ≤ C * r ^ 4 := by
  obtain ⟨B,hB,hIntegral⟩ := exists_unitHaar_lintegral_exp_distance_le hγ
  refine ⟨B,hB,?_⟩
  intro r hr
  let g (x : UnitTorus) := Real.exp (-(γ * (dist x 0 / r)))
  have hG : Continuous g := Real.continuous_exp.comp
    (continuous_const.mul ((continuous_id.dist continuous_const).div_const r)).neg
  change (∫ x, g x) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.exp_nonneg _) hG.aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  simpa only [g, dist_comm (0 : UnitTorus), neg_mul] using hIntegral hr (0 : UnitTorus)

private theorem dist_le_anchoredDiameter {n : ℕ} (u : Fin n → UnitTorus) (i : Fin n) :
    dist (u i) 0 ≤ uvVertexDiameter (Fin.cons 0 u) := by
  unfold uvVertexDiameter
  simpa only [Fin.cons_succ, Fin.cons_zero] using
    Finset.le_sup' (fun p : Fin (n + 1) × Fin (n + 1) ↦
      dist (Fin.cons (α := fun _ ↦ UnitTorus) 0 u p.1) (Fin.cons (α := fun _ ↦ UnitTorus) 0 u p.2))
      (Finset.mem_univ (i.succ,0))

theorem exists_integral_anchoredDiameter_exp_le {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r →
      (∫ u : Fin n → UnitTorus, Real.exp (-(γ * (uvVertexDiameter (Fin.cons 0 u) / r)))) ≤ C * r ^ (4 * n) := by
  let a := γ / ((n : ℝ) + 1)
  have ha : 0 < a := div_pos hγ (by positivity)
  obtain ⟨B,hB,hRadial⟩ := exists_integral_unitTorus_radial_exp_le ha
  refine ⟨B^n,pow_nonneg hB _,?_⟩
  intro r hr
  let g (x : UnitTorus) := Real.exp (-(a * (dist x 0 / r)))
  let W (u : Fin n → UnitTorus) := Real.exp (-(γ * (uvVertexDiameter (Fin.cons 0 u) / r)))
  have hG : Continuous g := Real.continuous_exp.comp
    (continuous_const.mul ((continuous_id.dist continuous_const).div_const r)).neg
  have hW : Continuous W := by
    have hD := uvScaledExteriorWeight_continuous (n := n) r 1 1
    have hdC : Continuous (fun u : Fin n → UnitTorus ↦ uvVertexDiameter (Fin.cons 0 u) / r) :=
      (hD.sub (continuous_const : Continuous (fun _ : Fin n → UnitTorus ↦ (1 : ℝ)))).congr
        fun u ↦ by simp [uvScaledExteriorWeight]
    exact Real.continuous_exp.comp (continuous_const.mul hdC).neg
  have hProd (u : Fin n → UnitTorus) : W u ≤ ∏ i, g (u i) := by
    have hSum : (∑ i, dist (u i) 0 / r) ≤ (n : ℝ) * (uvVertexDiameter (Fin.cons 0 u) / r) := by
      calc
        _ ≤ ∑ _i : Fin n, uvVertexDiameter (Fin.cons 0 u) / r := Finset.sum_le_sum fun i _ ↦
          div_le_div_of_nonneg_right (dist_le_anchoredDiameter u i) hr.le
        _ = _ := by simp
    have hA : a * n ≤ γ := by
      rw [show a * n = γ * ((n : ℝ) / ((n : ℝ) + 1)) by dsimp only [a]; ring]
      exact mul_le_of_le_one_right hγ.le ((div_le_one (by positivity)).mpr (by linarith))
    have h : a * (∑ i, dist (u i) 0 / r) ≤ γ * (uvVertexDiameter (Fin.cons 0 u) / r) := by
      refine (mul_le_mul_of_nonneg_left hSum ha.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hA (div_nonneg (uvVertexDiameter_nonneg _) hr.le)
    change Real.exp (-(γ * (uvVertexDiameter (Fin.cons 0 u) / r))) ≤ ∏ i, Real.exp (-(a * (dist (u i) 0 / r)))
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
    exact Real.exp_le_exp.mpr (neg_le_neg h)
  calc
    _ ≤ ∫ u : Fin n → UnitTorus, ∏ i, g (u i) := integral_mono
      (hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((continuous_finset_prod _ (fun i _ ↦ hG.comp (continuous_apply i))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) hProd
    _ = (∫ x, g x)^n := by rw [integral_fintype_prod_eq_prod]; simp
    _ ≤ _ := (pow_le_pow_left₀ (integral_nonneg (fun _ ↦ Real.exp_nonneg _)) (hRadial hr) n).trans_eq (by
      rw [mul_pow, ← pow_mul])

set_option maxHeartbeats 1300000 in
theorem exists_weighted_cumulant_crude_integral_le {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r T M D : ℝ}, 0 < r → 0 ≤ T → 0 ≤ M → 0 ≤ D →
      ∀ F : (Fin n → UnitTorus) → ℂ, Measurable F → (∀ z, ‖F z‖ ≤ M) →
      (∀ z, ‖F z‖ ≤ D * Real.exp (-(γ * (uvVertexDiameter (Fin.cons 0 z) / r)))) →
      (∫ z, uvScaledExteriorWeight r 8 z * ‖F z‖) ≤
        r ^ (4 * n) * ((16 : ℝ) ^ n * T ^ (4 * n) * (1 + 2 * T)^8 * M +
          C * D * Real.exp (-(γ * T / 4))) := by
  classical
  obtain ⟨B,hB,hIntegral⟩ := exists_integral_anchoredDiameter_exp_le (show 0 < γ / 4 by positivity) n
  let A := (1 + 9 / (γ / 2)) ^ (8 : ℕ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A * B,mul_nonneg hA hB,?_⟩
  intro r T M D hr hT hM hD F hF hNear hFar
  let Z := Fin n → UnitTorus
  let μ : Measure Z := volume
  let E : Set Z := univ.pi (fun _ ↦ Metric.closedBall (0 : UnitTorus) (r * T))
  let d (z : Z) := uvVertexDiameter (Fin.cons 0 z) / r
  let W (z : Z) := uvScaledExteriorWeight r 8 z * ‖F z‖
  have hE : MeasurableSet E := MeasurableSet.pi countable_univ fun _ _ ↦ Metric.isClosed_closedBall.measurableSet
  have hWC := uvScaledExteriorWeight_continuous (n := n) r 8 1
  obtain ⟨J,hJ⟩ := (isCompact_range hWC).bddAbove
  have hJ' (z : Z) : uvScaledExteriorWeight r 8 z ≤ J := hJ (mem_range_self z)
  have hNon (z : Z) : 0 ≤ uvScaledExteriorWeight r 8 z := zero_le_one.trans (uvScaledExteriorWeight_one_le hr 8 z)
  have hWi : Integrable W μ := (integrable_const (J * M)).mono' (hWC.measurable.mul hF.norm).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hNon z) (norm_nonneg _))]
      exact mul_le_mul (hJ' z) (hNear z) (norm_nonneg _) ((hNon z).trans (hJ' z)))
  have hVol : μ.real E ≤ (16 : ℝ)^n * r^(4*n) * T^(4*n) := by
    have hBall := (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((unitTorus_volume_closedBall_le (0 : UnitTorus)
      (mul_nonneg hr.le hT)))).trans_eq (ENNReal.toReal_ofReal (by positivity))
    change ((volume : Measure Z) E).toReal ≤ _
    rw [volume_pi]
    change ((Measure.pi (fun _ : Fin n ↦ (volume : Measure UnitTorus)))
      (univ.pi (fun _ ↦ Metric.closedBall (0 : UnitTorus) (r * T)))).toReal ≤ _
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    refine (pow_le_pow_left₀ ENNReal.toReal_nonneg hBall n).trans_eq ?_
    rw [mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num, mul_pow, ← pow_mul, mul_pow (r : ℝ) T]
    ac_rfl
  have hNearI : (∫ z in E, W z ∂μ) ≤ r ^ (4 * n) * ((16 : ℝ)^n * T^(4*n) * (1+2*T)^8 * M) := by
    have hNearD (z : Z) (hz : z ∈ E) : d z ≤ 2 * T := by
      change uvVertexDiameter (Fin.cons 0 z) / r ≤ 2 * T
      rw [div_le_iff₀ hr]
      unfold uvVertexDiameter
      apply Finset.sup'_le
      intro ⟨i,j⟩ _
      have hAll (i : Fin (n + 1)) : dist (Fin.cons (α := fun _ ↦ UnitTorus) 0 z i) 0 ≤ r*T := by
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa only [Fin.cons_zero, dist_self] using mul_nonneg hr.le hT
        · simpa only [Fin.cons_succ] using (Metric.mem_closedBall.mp (Set.mem_pi.mp hz j (mem_univ j)))
      have h := dist_triangle (Fin.cons (α := fun _ ↦ UnitTorus) 0 z i) 0 (Fin.cons (α := fun _ ↦ UnitTorus) 0 z j)
      rw [dist_comm (0 : UnitTorus) (Fin.cons (α := fun _ ↦ UnitTorus) 0 z j)] at h
      linarith only [h,hAll i,hAll j]
    have hI : (∫ z in E, W z ∂μ) ≤ ∫ _z in E, (1+2*T)^8 * M ∂μ := by
      refine integral_mono_ae hWi.integrableOn (integrable_const _) ?_
      filter_upwards [ae_restrict_mem (μ := μ) hE] with z hz
      have hW : uvScaledExteriorWeight r 8 z ≤ (1+2*T)^8 := by
        change (1 + d z)^8 ≤ _
        exact pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg (uvVertexDiameter_nonneg _) hr.le))
          (add_le_add_left (hNearD z hz) 1) _
      exact mul_le_mul hW (hNear z) (norm_nonneg _) (by positivity)
    rw [setIntegral_const, smul_eq_mul] at hI
    refine (hI.trans (mul_le_mul_of_nonneg_right hVol (by positivity))).trans_eq ?_
    ring
  have hFarI : (∫ z in Eᶜ, W z ∂μ) ≤ r ^ (4*n) * (A * B * D * Real.exp (-(γ*T/4))) := by
    let g (z : Z) := Real.exp (-((γ/4) * d z))
    have hGC : Continuous g := by
      have h := (uvScaledExteriorWeight_continuous (n := n) r 1 1).sub
        (continuous_const : Continuous (fun _ : Z ↦ (1 : ℝ)))
      have hdCont : Continuous d := h.congr fun z ↦ by simp [d,uvScaledExteriorWeight]
      exact Real.continuous_exp.comp (continuous_const.mul hdCont).neg
    have hGi : Integrable g μ := hGC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let c := A * D * Real.exp (-(γ*T/4))
    have hc : 0 ≤ c := by dsimp only [c]; positivity
    calc
      _ ≤ ∫ z in Eᶜ, c * g z ∂μ := by
        refine integral_mono_ae hWi.integrableOn (hGi.const_mul c).integrableOn ?_
        filter_upwards [ae_restrict_mem (μ := μ) hE.compl] with z hz
        have hD₀ : 0 ≤ d z := div_nonneg (uvVertexDiameter_nonneg _) hr.le
        have hDT : T ≤ d z := by
          apply le_of_not_gt
          intro h
          apply hz
          apply Set.mem_pi.mpr
          intro i _
          apply Metric.mem_closedBall.mpr
          exact (dist_le_anchoredDiameter z i).trans (((div_le_iff₀ hr).mp h.le).trans_eq (mul_comm T r))
        have hw : uvScaledExteriorWeight r 8 z ≤ A * Real.exp (γ/2 * d z) := by
          change (1 + d z)^8 ≤ _
          simpa only [A, Nat.cast_ofNat, show (8 : ℝ) + 1 = 9 by norm_num] using
            one_add_pow_le_scaled_exp (half_pos hγ) hD₀ 8
        refine (mul_le_mul hw (hFar z) (norm_nonneg _) (by positivity)).trans ?_
        change A * Real.exp (γ / 2 * d z) * (D * Real.exp (-(γ * d z))) ≤ _
        rw [show A * Real.exp (γ / 2 * d z) * (D * Real.exp (-(γ * d z))) =
          A * D * (Real.exp (-(γ / 4 * d z)) * Real.exp (-(γ / 4 * d z))) by
            calc
              _ = A * D * (Real.exp (γ / 2 * d z) * Real.exp (-(γ * d z))) := by ring
              _ = _ := by
                rw [← Real.exp_add, ← Real.exp_add, show γ / 2 * d z + -(γ * d z) =
                  -(γ / 4 * d z) + -(γ / 4 * d z) by ring]]
        have hExp : Real.exp (-(γ / 4 * d z)) ≤ Real.exp (-(γ * T / 4)) := by
          apply Real.exp_le_exp.mpr
          nlinarith only [mul_le_mul_of_nonneg_left hDT (show 0 ≤ γ / 4 by positivity)]
        change _ ≤ (A * D * Real.exp (-(γ*T/4))) * Real.exp (-(γ / 4 * d z))
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (mul_nonneg hA hD)) (Real.exp_nonneg _)
      _ ≤ c * ∫ z, g z ∂μ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hGi (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)) hc
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hIntegral hr) hc).trans_eq (by dsimp only [c]; ring)
  change (∫ z, W z ∂μ) ≤ _
  rw [← integral_add_compl hE hWi]
  exact (add_le_add hNearI hFarI).trans_eq (by ring)

end FixedMass
