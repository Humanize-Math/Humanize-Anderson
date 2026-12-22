import Critical.AlarmEndSpan
import Critical.AlarmEndUnweighted

/-! A uniform cluster bound on the physical kernels controls their
scale-normalized exponential endpoint mass. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance endClusterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance endClusterProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 620000

variable {n l : ℕ} {κ x K J : ℝ} {C : Ends (Fin n) → ℂ}
local notation "w" => Real.exp x

theorem Spread.mass (h : Spread κ w K C) (hk : 0 < κ) (hK : 0 ≤ K) (hn : n ≤ 4)
    (hl : l ≤ 7) (e : Fin n × Bool ≃ Fin (l+1)) (hj : SpatialCost (κ/16) J)
    (hc : Continuous C) (hs : ∀ a z, C (fun i => z i+a) = C z) :
    (∫ z, weighed (κ/1024) w C z) ≤ K/w^(6*n)*(J*w^4)^l := by
  letI : BorelSpace (Ends (Fin n)) := ends_borel
  let F (z) := Complex.ofReal (weighed (κ/1024) w C z)
  have he (z) : ‖F z‖ = weighed (κ/1024) w C z :=
    Complex.norm_real _ |>.trans (Real.norm_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))
  have hi : Integrable F :=
    (Complex.continuous_ofReal.comp (weighed_cont hc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ht (a : UnitTorus) (z : Ends (Fin n)) : F ((a + ·) ∘ z) = F z := by
    change F (fun i => a+z i) = F z
    simp only [F,weighed,extent,dist_add_right,add_comm a,hs]
  have hr := integral_norm_stationary_endpointKernel_eq_relative F hi ht e
  simp only [he] at hr
  rw [hr]
  have hg : Continuous (fun z : Fin l → UnitTorus => ∏ i, radial (κ/16) w (z i)) :=
    continuous_finset_prod _ fun i _ => (radial_cont _ _).comp (continuous_apply i)
  have hb := hg.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  refine (integral_mono_of_nonneg (.of_forall fun _ =>
    mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (hb.const_mul (K/w^(6*n)))
    (.of_forall (h.relative (Real.exp_pos _) hk hK hn hl e))).trans ?_
  rw [integral_const_mul,integral_fintype_prod_eq_pow,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (integral_nonneg (fun _ => (radial_pos _ _ _).le)) (hj.integral _ (Real.exp_pos _)) l)
    (by positivity)

theorem Spread.cost_bound (h : Spread κ w K C) (hk : 0 < κ) (hK : 0 ≤ K)
    (hn : n ≤ 4) (hp : 0 < n) (hj : SpatialCost (κ/16) J)
    (hc : Continuous C) (hs : ∀ a z, C (fun i => z i+a) = C z) :
    cost (κ/1024) x C ≤ K*(1+J)^7 := by
  have he : Fintype.card (Fin n × Bool) = Fintype.card (Fin ((2*n-1)+1)) := by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]
    omega
  have h₇ : 2*n-1 ≤ 7 := by omega
  have h₀ := h.mass hk hK hn h₇ (Fintype.equivOfCardEq he) hj hc hs
  have hJ := hj.bound
  have hw : 0 < w := Real.exp_pos _
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ (pow_nonneg hw.le 4))
    (pow_nonneg hw.le (2*n))).trans ?_
  have hi : J^(2*n-1) ≤ (1+J)^7 :=
    (pow_le_pow_left₀ hJ (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right hJ) h₇)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hi hK)
  rw [mul_pow,← pow_mul,div_eq_iff (pow_ne_zero _ hw.ne'),div_mul_eq_mul_div,
    div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ hw.ne')]
  rw [mul_assoc K, mul_assoc (J^(2*n-1)),← pow_add,
    mul_assoc (K * J^(2*n-1)),← pow_add,show 4*(2*n-1)+4 = 2*n+6*n by omega]
  ring

end Critical.Shield.Alarm.Mass.Force
