import PAM4D.BrownianBridge

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

/-- The mean of a single intermediate point in the Euclidean heat bridge. -/
def bridgeIntermediateMean (s t : ℝ) (x y : Space4) : Space4 :=
  (t / (s + t)) • x + (s / (s + t)) • y

theorem euclideanHeat4_bridge_product {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y z : Space4) :
    euclideanHeat4 s (x - z) * euclideanHeat4 t (z - y) =
      euclideanHeat4 (s + t) (x - y) *
        euclideanHeat4 (s * t / (s + t)) (z - bridgeIntermediateMean s t x y) := by
  have hst : 0 < s + t := add_pos hs ht
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hSq : -squareSum (x - z) / (4 * s) + -squareSum (z - y) / (4 * t) =
      -squareSum (x - y) / (4 * (s + t)) +
        -squareSum (z - bridgeIntermediateMean s t x y) / (4 * (s * t / (s + t))) := by
    simp only [squareSum, ← Finset.sum_neg_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [bridgeIntermediateMean, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hs.ne', ht.ne', hst.ne']
    ring
  have hCoeff : ((4 * Real.pi * s) ^ 2)⁻¹ * ((4 * Real.pi * t) ^ 2)⁻¹ =
      ((4 * Real.pi * (s + t)) ^ 2)⁻¹ * ((4 * Real.pi * (s * t / (s + t))) ^ 2)⁻¹ := by
    field_simp [hs.ne', ht.ne', hst.ne', hπ]
    ring
  simp only [euclideanHeat4, mul_mul_mul_comm _ (Real.exp _), ← Real.exp_add, hSq, hCoeff]

private theorem norm_sq_le_squareSum (x : Space4) : ‖x‖ ^ 2 ≤ squareSum x := by
  have hnorm : ‖x‖ ≤ Real.sqrt (squareSum x) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro j
    have h := Finset.single_le_sum (f := fun i : Fin 4 => (x i) ^ 2)
      (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
    simpa only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs, squareSum] using Real.sqrt_le_sqrt h
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt (squareSum_nonneg _))

private theorem euclideanHeat4_tail_point {q R : ℝ} (hq : 0 < q) (hR : 0 ≤ R) {x : Space4}
    (hx : R ≤ ‖x‖) : euclideanHeat4 q x ≤
      4 * Real.exp (-(R ^ 2) / (8 * q)) * euclideanHeat4 (2 * q) x := by
  have hSq := (pow_le_pow_left₀ hR hx 2).trans (norm_sq_le_squareSum x)
  have hExp : -squareSum x / (4 * q) ≤ -(R ^ 2) / (8 * q) + -squareSum x / (4 * (2 * q)) := by
    have h := (div_le_div_iff_of_pos_right (show 0 < 8 * q by positivity)).2 hSq
    linarith only [h, show -squareSum x / (4 * q) = -(squareSum x / (8 * q)) - squareSum x / (8 * q) by ring,
      show -squareSum x / (4 * (2 * q)) = -(squareSum x / (8 * q)) by ring,
      show -(R ^ 2) / (8 * q) = -(R ^ 2 / (8 * q)) by rw [neg_div]]
  have hCoeff : ((4 * Real.pi * q) ^ 2)⁻¹ = 4 * ((4 * Real.pi * (2 * q)) ^ 2)⁻¹ := by
    field_simp [hq.ne', Real.pi_pos.ne']
    ring
  simp only [euclideanHeat4]
  rw [hCoeff]
  calc
    _ ≤ (4 * ((4 * Real.pi * (2 * q)) ^ 2)⁻¹) *
        (Real.exp (-(R ^ 2) / (8 * q)) * Real.exp (-squareSum x / (4 * (2 * q)))) :=
      mul_le_mul_of_nonneg_left (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hExp) (by positivity)
    _ = _ := by ring

/-- Heat-weighted bound for an intermediate bridge point lying outside a
    cube centered at its mean. This gives a uniform spatial tail for
    potentials supported away from the straight line between the endpoints. -/
theorem euclideanHeatBridge_intermediate_tail {s t R : ℝ} (hs : 0 < s) (ht : 0 < t) (hR : 0 ≤ R)
    (x y : Space4) :
    (∫⁻ z in {z | R ≤ ‖z - bridgeIntermediateMean s t x y‖},
      euclideanHeatTransition s x z * euclideanHeatTransition t z y) ≤
      ENNReal.ofReal (4 * Real.exp (-(R ^ 2) / (8 * (s * t / (s + t))))) *
        euclideanHeatTransition (s + t) x y := by
  let q := s * t / (s + t)
  let w := bridgeIntermediateMean s t x y
  let c := 4 * Real.exp (-(R ^ 2) / (8 * q))
  have hq : 0 < q := by dsimp [q]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let E := {z : Space4 | R ≤ ‖z - w‖}
  have hE : MeasurableSet E := measurableSet_le measurable_const (measurable_id.sub_const w).norm
  have hP : Measurable (fun z => ENNReal.ofReal (euclideanHeat4 (2 * q) (z - w))) :=
    ((euclideanHeat4_measurable (2 * q)).comp (measurable_id.sub_const w)).ennreal_ofReal
  change (∫⁻ z in E, _) ≤ ENNReal.ofReal c * _
  calc
    _ ≤ ∫⁻ z in E, (ENNReal.ofReal c * euclideanHeatTransition (s + t) x y) *
        ENNReal.ofReal (euclideanHeat4 (2 * q) (z - w)) := by
      apply setLIntegral_mono' hE
      intro z hz
      simp only [euclideanHeatTransition, ← ENNReal.ofReal_mul (euclideanHeat4_nonneg s _),
        euclideanHeat4_bridge_product hs ht, ENNReal.ofReal_mul (euclideanHeat4_nonneg (s + t) _)]
      have h := ENNReal.ofReal_le_ofReal (euclideanHeat4_tail_point hq hR hz)
      rw [ENNReal.ofReal_mul hc] at h
      simpa only [mul_left_comm, mul_assoc] using mul_le_mul_left' h
        (ENNReal.ofReal (euclideanHeat4 (s + t) (x - y)))
    _ ≤ ∫⁻ z, (ENNReal.ofReal c * euclideanHeatTransition (s + t) x y) *
        ENNReal.ofReal (euclideanHeat4 (2 * q) (z - w)) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [lintegral_const_mul _ hP]
      have hMass : (∫⁻ z, ENNReal.ofReal (euclideanHeat4 (2 * q) (z - w))) = 1 := by
        have hq' : 0 < 2 * q := by positivity
        calc
          _ = ∫⁻ z, ENNReal.ofReal (euclideanHeat4 (2 * q) z) := by
            simpa only [sub_eq_add_neg] using lintegral_add_right_eq_self
              (fun z : Space4 => ENNReal.ofReal (euclideanHeat4 (2 * q) z)) (-w)
          _ = _ := by
            rw [← ofReal_integral_eq_lintegral_ofReal (euclideanHeat4_integrable hq')
              (.of_forall fun _ => euclideanHeat4_nonneg _ _), euclideanHeat4_integral hq', ENNReal.ofReal_one]
      rw [hMass, mul_one]

/-- A bridge with both endpoints in the inner cube has exponentially small
    heat-weighted mass outside the larger cube at any intermediate time.
    The constant in the exponent depends only on the total time. -/
theorem euclideanHeatBridge_outside_cube {s t r R : ℝ} (hs : 0 < s) (ht : 0 < t) (hR : 0 ≤ R)
    (x y : Space4) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    (∫⁻ z in {z : Space4 | r + R ≤ ‖z‖},
      euclideanHeatTransition s x z * euclideanHeatTransition t z y) ≤
      ENNReal.ofReal (4 * Real.exp (-(R ^ 2) / (2 * (s + t)))) *
        euclideanHeatTransition (s + t) x y := by
  have hst : 0 < s + t := add_pos hs ht
  let w := bridgeIntermediateMean s t x y
  have hw : ‖w‖ ≤ r := by
    change ‖(t / (s + t)) • x + (s / (s + t)) • y‖ ≤ r
    calc
      _ ≤ ‖(t / (s + t)) • x‖ + ‖(s / (s + t)) • y‖ := norm_add_le _ _
      _ ≤ (t / (s + t)) * r + (s / (s + t)) * r := by
        simp only [norm_smul, Real.norm_of_nonneg (div_nonneg ht.le hst.le),
          Real.norm_of_nonneg (div_nonneg hs.le hst.le)]
        exact add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
          (mul_le_mul_of_nonneg_left hy (by positivity))
      _ = _ := by
        field_simp [hst.ne']
        ring
  have hSub : {z : Space4 | r + R ≤ ‖z‖} ⊆ {z : Space4 | R ≤ ‖z - w‖} := by
    intro z hz
    change r + R ≤ ‖z‖ at hz
    change R ≤ ‖z - w‖
    have h := norm_add_le (z - w) w
    rw [sub_add_cancel] at h
    linarith only [hz, h, hw]
  have hq : 0 < s * t / (s + t) := by positivity
  have hq' : 8 * (s * t / (s + t)) ≤ 2 * (s + t) := by
    calc
      _ = (8 * s * t) / (s + t) := by ring
      _ ≤ _ := (div_le_iff₀ hst).mpr (by nlinarith [sq_nonneg (s - t)])
  refine (lintegral_mono' (Measure.restrict_mono hSub le_rfl) le_rfl).trans ?_
  refine (euclideanHeatBridge_intermediate_tail hs ht hR x y).trans ?_
  apply mul_le_mul_right'
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  simpa only [neg_div] using neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg R) (by positivity : 0 < 8 * (s * t / (s + t))) hq')

end PAM4D
