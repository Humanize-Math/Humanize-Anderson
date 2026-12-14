import PAM4D.BridgeUnboundedMoment
import PAM4D.BridgeDysonJoint
import PAM4D.WholeGaussianKernel

/-! Weighted estimates for the actual periodic and linearly growing
Euclidean Dyson kernels on the time support of the cutoff. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

namespace PAM4D

theorem euclidean_bridgeDysonKernel_linear_norm_bound (U : Space4 → ℂ) {a b r t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t)
    (hU : ∀ z, ‖U z‖ ≤ a + b * ‖z‖) (x y : Space4) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖bridgeDysonKernel volume euclideanHeatTransition U t x y‖ ≤
      33 * euclideanHeat4 t (x - y) * Real.exp (2 * t * a + 2 * t * b * r + 2 * b ^ 2 * t ^ 3) := by
  let β := 2 * t
  let C := euclideanHeat4 t (x - y) *
    (Real.exp (β * a) * (16 * Real.exp (β * b * r + (β * b) ^ 2 * t / 2)))
  have hr : 0 ≤ r := (norm_nonneg x).trans hx
  have hβ : 0 < β := by dsimp [β]; positivity
  have hRatio : t / β = 1 / 2 := by dsimp [β]; field_simp [ht.ne']; ring
  have hHalf : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hGeom := (hasSum_coe_mul_geometric_of_norm_lt_one hHalf).summable
  have hGeom' : Summable (fun n : ℕ => (n + 1 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hGeom
  have hGeomSum : (∑' n : ℕ, (n + 1 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) = 2 := by
    have h := hGeom.tsum_eq_zero_add
    rw [tsum_coe_mul_geometric_of_norm_lt_one hHalf] at h
    norm_num at h
    simpa using h.symm
  let f (n : ℕ) := bridgeDysonTerm volume euclideanHeatTransition U n t x y
  have hF : Summable (fun n => ‖f n‖) := euclidean_bridgeDysonTerm_linear_norm_summable U ha hb ht hU x y
  have hF0 : ‖f 0‖ = euclideanHeat4 t (x - y) := by
    have h0 : (euclideanHeatTransition t x y).toReal ≠ 0 :=
      (ENNReal.toReal_pos (euclideanHeatTransition_pos ht x y).ne' (euclideanHeatTransition_lt_top t x y).ne).ne'
    dsimp only [f]
    rw [bridgeDysonTerm_zero volume euclideanHeatTransition U t x y h0, norm_smul, norm_one, mul_one,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, euclideanHeatTransition,
      ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _)]
  have hMaj (n : ℕ) : ‖f (n + 1)‖ ≤ C * ((n + 1 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) := by
    simpa only [hRatio] using euclidean_bridgeDysonTerm_linear_bound U ha hb hβ ht hU n x y hx hy
  let D := 2 * t * a + 2 * t * b * r + 2 * b ^ 2 * t ^ 3
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : C * 2 = 32 * euclideanHeat4 t (x - y) * Real.exp D := by
    dsimp [C, D, β]
    have he : (2 * t * b) ^ 2 * t / 2 = 2 * b ^ 2 * t ^ 3 := by ring
    rw [he]
    simp only [Real.exp_add]
    ring
  calc
    _ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hF
    _ = euclideanHeat4 t (x - y) + ∑' n, ‖f (n + 1)‖ := by rw [hF.tsum_eq_zero_add, hF0]
    _ ≤ euclideanHeat4 t (x - y) + ∑' n : ℕ, C * ((n + 1 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) :=
      add_le_add_left (((summable_nat_add_iff 1).mpr hF).tsum_le_tsum hMaj (hGeom'.mul_left C)) _
    _ = euclideanHeat4 t (x - y) + 32 * euclideanHeat4 t (x - y) * Real.exp D := by
      rw [hGeom'.tsum_mul_left, hGeomSum, hC]
    _ ≤ _ := by
      have h := le_mul_of_one_le_right (euclideanHeat4_nonneg t (x - y)) (Real.one_le_exp hD)
      linarith only [h]

private theorem euclideanHeat4_bound_time {τ t : ℝ} (hτ : 0 < τ) (htt : τ ≤ t) (z : Space4) :
    euclideanHeat4 t z ≤ ((4 * Real.pi * τ) ^ 2)⁻¹ := by
  have ht := hτ.trans_le htt
  unfold euclideanHeat4
  have hExp : Real.exp (-squareSum z / (4 * t)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (squareSum_nonneg z)) (by positivity))
  calc
    _ ≤ ((4 * Real.pi * t) ^ 2)⁻¹ := by
      simpa using mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ ((4 * Real.pi * t) ^ 2)⁻¹)
    _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left htt (by positivity)) 2)

theorem euclidean_dyson_positive_time_majorant (U : Space4 → ℂ) {a b τ T t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hτ : 0 < τ) (ht : t ∈ Icc τ T)
    (hU : ∀ z, ‖U z‖ ≤ a + b * ‖z‖) (x y : Space4) :
    ‖bridgeDysonKernel volume euclideanHeatTransition U t x y‖ ≤
      (33 * ((4 * Real.pi * τ) ^ 2)⁻¹ * Real.exp (2 * b ^ 2 * T ^ 3)) *
        Real.exp (2 * T * a) * Real.exp (2 * T * b * ‖x‖) * Real.exp (2 * T * b * ‖y‖) := by
  have ht₀ := hτ.trans_le ht.1
  have hT := ht₀.trans_le ht.2
  have hX : ‖x‖ ≤ ‖x‖ + ‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hY : ‖y‖ ≤ ‖x‖ + ‖y‖ := le_add_of_nonneg_left (norm_nonneg _)
  have hExp : 2 * t * a + 2 * t * b * (‖x‖ + ‖y‖) + 2 * b ^ 2 * t ^ 3 ≤
      2 * T * a + 2 * T * b * ‖x‖ + 2 * T * b * ‖y‖ + 2 * b ^ 2 * T ^ 3 := by
    have h₁ := mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2 * a)
    have h₂ := mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2 * b * (‖x‖ + ‖y‖))
    have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀.le ht.2 3) (by positivity : 0 ≤ 2 * b ^ 2)
    nlinarith only [h₁, h₂, h₃]
  calc
    _ ≤ _ := euclidean_bridgeDysonKernel_linear_norm_bound U ha hb ht₀ hU x y hX hY
    _ ≤ 33 * ((4 * Real.pi * τ) ^ 2)⁻¹ * Real.exp
        (2 * T * a + 2 * T * b * ‖x‖ + 2 * T * b * ‖y‖ + 2 * b ^ 2 * T ^ 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (euclideanHeat4_bound_time hτ ht.1 _) (by norm_num))
        (Real.exp_le_exp.mpr hExp) (Real.exp_nonneg _) (by positivity)
    _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring

theorem periodic_dyson_positive_time_majorant : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {L a τ T t : ℝ} [Fact (0 < L)], 1 ≤ L → 0 ≤ a → 0 < τ → t ∈ Icc τ T →
      ∀ (U : PAMTorus L → ℂ), (∀ z, ‖U z‖ ≤ a) → ∀ x y : Space4,
        ‖bridgeDysonKernel (periodMeasure4 L) (periodicHeatTransition L) (U ∘ torusProjection4 L) t x y‖ ≤
        (K * (τ⁻¹ ^ 2 + 1)) * Real.exp (T * a) := by
  obtain ⟨K, hK, hHeat⟩ := periodHeat4Real_uniform
  refine ⟨K, hK, ?_⟩
  intro L a τ T t hL hL₁ ha hτ ht U hU x y
  have ht₀ := hτ.trans_le ht.1
  have hHeat' : periodHeat4Real L t (x - y) ≤ K * (τ⁻¹ ^ 2 + 1) := by
    refine (hHeat hL.out ht₀ _).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hK)
    · exact pow_le_pow_left₀ (inv_nonneg.mpr ht₀.le) (inv_anti₀ hτ ht.1) 2
    · simpa only [inv_one, one_pow] using pow_le_pow_left₀ (inv_nonneg.mpr hL.out.le) (inv_anti₀ zero_lt_one hL₁) 4
  have hNorm := norm_tsum_le_tsum_norm (periodic_bridgeDysonTerm_norm_summable hL.out
    (U ∘ torusProjection4 L) ha (fun z => hU _) ht₀ x y)
  refine (hNorm.trans (periodic_bridgeDysonKernel_absolute_bound hL.out _ ha (fun z => hU _) ht₀ x y)).trans ?_
  have hExp : a * t ≤ T * a := by
    rw [mul_comm a t]
    exact mul_le_mul_of_nonneg_right ht.2 ha
  exact mul_le_mul hHeat' (Real.exp_le_exp.mpr hExp) (Real.exp_nonneg _) (by positivity)

private theorem space4_norm_le_bracket (x : Space4) : ‖x‖ ≤ Real.sqrt (1 + squareSum x) := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro j
  have h := Finset.single_le_sum (f := fun i : Fin 4 => (x i) ^ 2)
    (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
  have h' : (x j) ^ 2 ≤ 1 + squareSum x := h.trans (le_add_of_nonneg_left zero_le_one)
  simpa only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using Real.sqrt_le_sqrt h'

private theorem wholeGaussianWeight_absorb_linear {α p d : ℝ} (hα : 0 < α) (hp : 1 < p) (hd : 0 ≤ d) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : Space4,
      wholeGaussianWeight α p x * Real.exp (d * ‖x‖) ≤ B * wholeGaussianWeight (α / 2) p x := by
  obtain ⟨S, hS⟩ := eventually_atTop.1 (eventual_absorb_linear_in_power (a := d) hα hp)
  let R := max 0 S
  let B := Real.exp (d * R)
  have hR : 0 ≤ R := le_max_left _ _
  have hB : 1 ≤ B := Real.one_le_exp (mul_nonneg hd hR)
  refine ⟨B, hB, fun x => ?_⟩
  let s := Real.sqrt (1 + squareSum x)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hx : ‖x‖ ≤ s := space4_norm_le_bracket x
  change Real.exp (-α * s ^ p) * Real.exp (d * ‖x‖) ≤ B * Real.exp (-(α / 2) * s ^ p)
  by_cases h : R ≤ s
  · rw [← Real.exp_add]
    calc
      _ ≤ Real.exp (d * s - α * s ^ p) := by
        apply Real.exp_le_exp.mpr
        linarith only [mul_le_mul_of_nonneg_left hx hd]
      _ ≤ Real.exp (-(α / 2) * s ^ p) := hS s ((le_max_right _ _).trans h)
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_nonneg _) hB
  · have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hx.trans (le_of_not_ge h)) hd)
    have h₂ : Real.exp (-α * s ^ p) ≤ Real.exp (-(α / 2) * s ^ p) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hs _)
    calc
      _ ≤ Real.exp (-(α / 2) * s ^ p) * B :=
        mul_le_mul h₂ h₁ (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ = _ := mul_comm _ _

def bridgeTransferWeight (α p d : ℝ) (x : Space4) : ℝ≥0∞ :=
  ENNReal.ofReal (wholeGaussianWeight α p x * Real.exp (d * ‖x‖))

theorem bridgeTransferWeight_measurable (α p d : ℝ) (hp : 0 ≤ p) : Measurable (bridgeTransferWeight α p d) :=
  ((wholeGaussianWeight_measurable α hp).mul ((continuous_const.mul continuous_norm).measurable.exp)).ennreal_ofReal

theorem bridgeTransferWeight_lintegral_tail {α p d : ℝ} (hα : 0 < α) (hp : 1 < p) (hd : 0 ≤ d) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ (∫⁻ x, bridgeTransferWeight α p d x) ≤ B ∧
      ∀ {R : ℝ}, 0 ≤ R → (∫⁻ x in {x : Space4 | R < ‖x‖}, bridgeTransferWeight α p d x) ≤
        B * ENNReal.ofReal (Real.exp (-(α / 4) * R ^ p)) := by
  obtain ⟨K, hK, hAbsorb⟩ := wholeGaussianWeight_absorb_linear hα hp hd
  have hK₀ := zero_le_one.trans hK
  let v (x : Space4) := ENNReal.ofReal (wholeGaussianWeight (α / 4) p x)
  have hv : Measurable v := (wholeGaussianWeight_measurable (α / 4) (by linarith)).ennreal_ofReal
  let B := ENNReal.ofReal K * ∫⁻ x, v x
  have hI : (∫⁻ x, v x) < ∞ := by
    dsimp [v]
    rw [← ofReal_integral_eq_lintegral_ofReal (wholeGaussianWeight_integrable (by positivity : 0 < α / 4) hp.le)
      (Eventually.of_forall (wholeGaussianWeight_nonneg (α / 4) p))]
    exact ENNReal.ofReal_lt_top
  refine ⟨B, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI, ?_, ?_⟩
  · calc
      _ ≤ ∫⁻ x, ENNReal.ofReal K * v x := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal (wholeGaussianWeight α p x * Real.exp (d * ‖x‖)) ≤ _
        dsimp only [v]
        rw [← ENNReal.ofReal_mul hK₀]
        apply ENNReal.ofReal_le_ofReal
        refine (hAbsorb x).trans (mul_le_mul_of_nonneg_left ?_ hK₀)
        unfold wholeGaussianWeight
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right (by linarith)
        exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
      _ = _ := lintegral_const_mul _ hv
  · intro R hR
    let c := ENNReal.ofReal (Real.exp (-(α / 4) * R ^ p))
    have hS : MeasurableSet {x : Space4 | R < ‖x‖} := measurableSet_lt measurable_const measurable_id.norm
    calc
      _ ≤ ∫⁻ x in {x : Space4 | R < ‖x‖}, (ENNReal.ofReal K * c) * v x := by
        apply setLIntegral_mono' hS
        intro x hx
        have hP : R ^ p ≤ Real.sqrt (1 + squareSum x) ^ p :=
          Real.rpow_le_rpow hR (hx.le.trans (space4_norm_le_bracket x)) (by linarith)
        have hTail : wholeGaussianWeight (α / 2) p x ≤
            Real.exp (-(α / 4) * R ^ p) * wholeGaussianWeight (α / 4) p x := by
          unfold wholeGaussianWeight
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith only [mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ α / 4)]
        change ENNReal.ofReal (wholeGaussianWeight α p x * Real.exp (d * ‖x‖)) ≤ _
        dsimp only [c, v]
        rw [← ENNReal.ofReal_mul hK₀, ← ENNReal.ofReal_mul (mul_nonneg hK₀ (Real.exp_nonneg _))]
        exact ENNReal.ofReal_le_ofReal ((hAbsorb x).trans (by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hTail hK₀))
      _ ≤ ∫⁻ x, (ENNReal.ofReal K * c) * v x := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = B * c := by rw [lintegral_const_mul _ hv]; dsimp [B]; ac_rfl

def bridgeTransferWeightedDifference {L : ℝ} (α p : ℝ) (U : PAMTorus L → ℂ) (V : Space4 → ℂ)
    (t : ℝ) (z : Space4 × Space4) : ℝ≥0∞ :=
  ENNReal.ofReal (wholeGaussianWeight α p z.1) * ENNReal.ofReal (wholeGaussianWeight α p z.2) *
    ENNReal.ofReal ‖bridgeDysonKernel (periodMeasure4 L) (periodicHeatTransition L)
      (U ∘ torusProjection4 L) t z.1 z.2 - bridgeDysonKernel volume euclideanHeatTransition V t z.1 z.2‖

private theorem bridgeTransferWeightedDifference_majorant {A b τ T : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hτ : 0 < τ) (hT : 0 < T) : ∃ K : ℝ, 0 ≤ K ∧
      ∀ {L : ℝ} [Fact (0 < L)], 1 ≤ L → ∀ (U : PAMTorus L → ℂ) (V : Space4 → ℂ),
        (∀ z, ‖U z‖ ≤ A * L) → (∀ z, ‖V z‖ ≤ A * L + b * ‖z‖) →
        ∀ {t : ℝ}, t ∈ Icc τ T → ∀ (α p : ℝ) (z : Space4 × Space4),
          bridgeTransferWeightedDifference α p U V t z ≤ ENNReal.ofReal (K * Real.exp (2 * T * A * L)) *
            (bridgeTransferWeight α p (2 * T * b) z.1 * bridgeTransferWeight α p (2 * T * b) z.2) := by
  obtain ⟨Kp, hKp, hPeriod⟩ := periodic_dyson_positive_time_majorant
  let Cp := Kp * (τ⁻¹ ^ 2 + 1)
  let Ce := 33 * ((4 * Real.pi * τ) ^ 2)⁻¹ * Real.exp (2 * b ^ 2 * T ^ 3)
  have hCp : 0 ≤ Cp := by dsimp [Cp]; positivity
  have hCe : 0 ≤ Ce := by dsimp [Ce]; positivity
  refine ⟨Cp + Ce, add_nonneg hCp hCe, ?_⟩
  intro L hL hL₁ U V hU hV t ht α p z
  let E := Real.exp (2 * T * A * L)
  let E₁ := Real.exp (2 * T * b * ‖z.1‖)
  let E₂ := Real.exp (2 * T * b * ‖z.2‖)
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hE₁ : 1 ≤ E₁ := Real.one_le_exp (by positivity)
  have hE₂ : 1 ≤ E₂ := Real.one_le_exp (by positivity)
  have hW₁ := wholeGaussianWeight_nonneg α p z.1
  have hW₂ := wholeGaussianWeight_nonneg α p z.2
  let P := bridgeDysonKernel (periodMeasure4 L) (periodicHeatTransition L) (U ∘ torusProjection4 L) t z.1 z.2
  let Q := bridgeDysonKernel volume euclideanHeatTransition V t z.1 z.2
  have hQ : ‖Q‖ ≤ Ce * E * E₁ * E₂ := by
    have h := euclidean_dyson_positive_time_majorant V (mul_nonneg hA hL.out.le) hb hτ ht hV z.1 z.2
    simpa only [Q, Ce, E, E₁, E₂, mul_assoc] using h
  have hP : ‖P‖ ≤ Cp * E * E₁ * E₂ := by
    have h := hPeriod hL₁ (mul_nonneg hA hL.out.le) hτ ht U hU z.1 z.2
    have hExp : Real.exp (T * (A * L)) ≤ E := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg (mul_nonneg hT.le hA) hL.out.le]
    exact (h.trans (mul_le_mul_of_nonneg_left hExp hCp)).trans
      ((le_mul_of_one_le_right (mul_nonneg hCp hE) hE₁).trans
        (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hCp hE) (zero_le_one.trans hE₁)) hE₂))
  have hPQ : ‖P - Q‖ ≤ (Cp + Ce) * E * E₁ * E₂ :=
    (norm_sub_le _ _).trans ((add_le_add hP hQ).trans_eq (by ring))
  change ENNReal.ofReal (wholeGaussianWeight α p z.1) * ENNReal.ofReal (wholeGaussianWeight α p z.2) *
    ENNReal.ofReal ‖P - Q‖ ≤ ENNReal.ofReal ((Cp + Ce) * E) *
      (ENNReal.ofReal (wholeGaussianWeight α p z.1 * E₁) * ENNReal.ofReal (wholeGaussianWeight α p z.2 * E₂))
  rw [← ENNReal.ofReal_mul hW₁, ← ENNReal.ofReal_mul (mul_nonneg hW₁ hW₂),
    ← ENNReal.ofReal_mul (mul_nonneg hW₁ (zero_le_one.trans hE₁)),
    ← ENNReal.ofReal_mul (mul_nonneg (add_nonneg hCp hCe) hE)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hPQ (mul_nonneg hW₁ hW₂)).trans_eq (by ring))

private theorem bridgeTransfer_product_exterior {W : Space4 → ℝ≥0∞} (hW : Measurable W) {R : ℝ}
    {B c : ℝ≥0∞} (hAll : (∫⁻ x, W x) ≤ B) (hTail : (∫⁻ x in {x : Space4 | R < ‖x‖}, W x) ≤ B * c) :
    (∫⁻ z in {z : Space4 × Space4 | R < ‖z.1‖ ∨ R < ‖z.2‖}, W z.1 * W z.2
      ∂(volume : Measure Space4).prod volume) ≤ 2 * B ^ 2 * c := by
  let E := {x : Space4 | R < ‖x‖}
  let F (z : Space4 × Space4) := W z.1 * W z.2
  have hF : Measurable F := (hW.comp measurable_fst).mul (hW.comp measurable_snd)
  have hUnion : {z : Space4 × Space4 | R < ‖z.1‖ ∨ R < ‖z.2‖} = (E ×ˢ univ) ∪ (univ ×ˢ E) := by
    ext z
    simp [E]
  have hLeft : (∫⁻ z in E ×ˢ univ, F z ∂(volume : Measure Space4).prod volume) ≤ (B * c) * B := by
    rw [setLIntegral_prod F hF.aemeasurable, Measure.restrict_univ]
    simp_rw [F, lintegral_const_mul _ hW, lintegral_mul_const _ hW]
    exact mul_le_mul' hTail hAll
  have hRight : (∫⁻ z in univ ×ˢ E, F z ∂(volume : Measure Space4).prod volume) ≤ (B * c) * B := by
    rw [setLIntegral_prod_symm F hF.aemeasurable, Measure.restrict_univ]
    simp_rw [F, lintegral_mul_const _ hW, lintegral_const_mul _ hW]
    simpa only [mul_comm B (B * c)] using mul_le_mul' hAll hTail
  rw [hUnion]
  exact ((lintegral_union_le F _ _).trans (add_le_add hLeft hRight)).trans_eq (by
    rw [pow_two, two_mul, add_mul]
    ac_rfl)

/-- The actual weighted difference on the exterior pair of the growing
box has stretched-exponential decay at all times in `[τ,T]`. -/
theorem bridgeTransferWeightedDifference_exterior {A b α p τ T : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hα : 0 < α) (hp : 1 < p) (hτ : 0 < τ) (hT : 0 < T) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (U : PAMTorus L → ℂ) (V : Space4 → ℂ),
        (∀ z, ‖U z‖ ≤ A * L) → (∀ z, ‖V z‖ ≤ A * L + b * ‖z‖) →
        ∀ t ∈ Icc τ T,
          (∫⁻ z in {z : Space4 × Space4 | L / 16 < ‖z.1‖ ∨ L / 16 < ‖z.2‖},
            bridgeTransferWeightedDifference α p U V t z ∂(volume : Measure Space4).prod volume) ≤
            C * ENNReal.ofReal (Real.exp (-c * L ^ p)) := by
  obtain ⟨K, hK, hMajor⟩ := bridgeTransferWeightedDifference_majorant hA hb hτ hT
  obtain ⟨B, hB, hAll, hTail⟩ := bridgeTransferWeight_lintegral_tail hα hp (by positivity : 0 ≤ 2 * T * b)
  let c := (α / 4) / (16 : ℝ) ^ p
  have hc : 0 < c := by dsimp [c]; positivity
  let C := ENNReal.ofReal K * (2 * B ^ 2)
  have hC : C < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top 2) (ENNReal.pow_lt_top hB))
  refine ⟨C, hC, c / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventual_absorb_linear_in_power (a := 2 * T * A) hc hp]
    with L hL hAbsorb
  intro U V hU hV t ht
  letI : Fact (0 < L) := ⟨zero_lt_one.trans_le hL⟩
  let W := bridgeTransferWeight α p (2 * T * b)
  let S := {z : Space4 × Space4 | L / 16 < ‖z.1‖ ∨ L / 16 < ‖z.2‖}
  have hW := bridgeTransferWeight_measurable α p (by linarith) (d := 2 * T * b)
  have hF : Measurable (fun z : Space4 × Space4 => W z.1 * W z.2) :=
    (hW.comp measurable_fst).mul (hW.comp measurable_snd)
  calc
    _ ≤ ∫⁻ z in S, ENNReal.ofReal (K * Real.exp (2 * T * A * L)) * (W z.1 * W z.2)
        ∂(volume : Measure Space4).prod volume :=
      lintegral_mono fun z => hMajor hL U V hU hV ht α p z
    _ ≤ ENNReal.ofReal (K * Real.exp (2 * T * A * L)) *
        (2 * B ^ 2 * ENNReal.ofReal (Real.exp (-(α / 4) * (L / 16) ^ p))) := by
      rw [lintegral_const_mul _ hF]
      exact mul_le_mul_left' (bridgeTransfer_product_exterior hW hAll (hTail (by positivity))) _
    _ = C * ENNReal.ofReal (Real.exp ((2 * T * A) * L - c * L ^ p)) := by
      have hPow : -(α / 4) * (L / 16) ^ p = -(c * L ^ p) := by
        rw [Real.div_rpow (by positivity) (by norm_num)]
        dsimp [c]
        ring
      dsimp [C]
      rw [hPow, ENNReal.ofReal_mul hK, sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      ac_rfl
    _ ≤ _ := mul_le_mul_left' (ENNReal.ofReal_le_ofReal hAbsorb) C

private theorem bridgeLinearInterior_pointwise {A b τ T : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hτ : 0 < τ) (hT : 0 < T) : ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (U : PAMTorus L → ℂ) (V : Space4 → ℂ), Measurable U → Measurable V →
        (∀ z, ‖U z‖ ≤ A * L) → (∀ z, ‖V z‖ ≤ A * L + b * ‖z‖) →
        (∀ z, ‖z‖ < L / 8 → U (torusProjection4 L z) = V z) →
        ∀ t ∈ Icc τ T, ∀ x y : Space4, ‖x‖ ≤ L / 16 → ‖y‖ ≤ L / 16 →
        ‖bridgeDysonKernel (periodMeasure4 L) (periodicHeatTransition L) (U ∘ torusProjection4 L) t x y -
          bridgeDysonKernel volume euclideanHeatTransition V t x y‖ ≤ K * Real.exp (-c * L ^ 2) := by
  obtain ⟨K, hK, hImage⟩ := periodHeat4Real_local_image_error_scaled
  let c := (1024 * T)⁻¹
  let d := 2 * T * A + 2 * T * b / 16
  let H := ((4 * Real.pi * τ) ^ 2)⁻¹
  let K1 := K / τ ^ 2
  let K2 := 64 * H * Real.exp (2 * b ^ 2 * T ^ 3)
  have hc : 0 < c := by dsimp [c]; positivity
  have hK1 : 0 ≤ K1 := by dsimp [K1]; positivity
  have hK2 : 0 ≤ K2 := by dsimp [K2, H]; positivity
  refine ⟨K1 + K2, c / 2, add_nonneg hK1 hK2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * Real.sqrt T),
    eventual_absorb_linear_in_power (a := d) hc (show (1 : ℝ) < 2 by norm_num)] with L hL₁ hL₂ hAbsorb
  intro U V hUm hVm hU hV hEq t ht x y hx hy
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  letI : Fact (0 < L) := ⟨hL⟩
  have ht₀ := hτ.trans_le ht.1
  let R := L / 16
  let E := Real.exp (d * L - c * L ^ 2)
  have hTL : 2 * Real.sqrt t ≤ L :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) (by norm_num)).trans hL₂
  have hxy : ‖x - y‖ ≤ L / 2 := (norm_sub_le _ _).trans (by linarith)
  have hImage' : periodHeat4Real L t (x - y) - euclideanHeat4 t (x - y) ≤
      K1 * Real.exp (-(L ^ 2) / (32 * t)) := by
    have h := hImage ht₀ hTL (x - y) hxy
    have h' : periodHeat4Real L t (x - y) - euclideanHeat4 t (x - y) ≤
        (K * Real.exp (-(L ^ 2) / (32 * t))) / t ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos ht₀)).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg t)).trans h
    refine h'.trans ?_
    calc
      _ ≤ (K * Real.exp (-(L ^ 2) / (32 * t))) / τ ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hτ.le ht.1 2)
      _ = _ := by dsimp [K1]; ring
  have hInv1 : c ≤ (32 * t)⁻¹ := inv_anti₀ (by positivity) (by linarith [ht.2, ht₀])
  have hInv2 : c ≤ (1024 * t)⁻¹ := inv_anti₀ (by positivity) (by linarith [ht.2])
  have hPow1 : -(L ^ 2) / (32 * t) ≤ -(c * L ^ 2) := by
    rw [div_eq_mul_inv]
    nlinarith only [mul_le_mul_of_nonneg_right hInv1 (sq_nonneg L)]
  have hPow2 : -(R ^ 2 / (4 * t)) ≤ -(c * L ^ 2) := by
    have he : R ^ 2 / (4 * t) = (1024 * t)⁻¹ * L ^ 2 := by dsimp [R]; field_simp [ht₀.ne']; ring
    rw [he]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hInv2 (sq_nonneg L))
  have hAL : 0 ≤ A * L := mul_nonneg hA hL.le
  have hCost : 2 * t * (A * L) + 2 * t * b * R ≤ d * L := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by norm_num : (0 : ℝ) ≤ 2)) hAL
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by norm_num : (0 : ℝ) ≤ 2))
      (mul_nonneg hb (show 0 ≤ R by dsimp [R]; positivity))
    dsimp [R, d] at *
    nlinarith only [h₁, h₂]
  have hCost1 : A * L * t ≤ d * L := by
    have hnon : 0 ≤ A * L * t + 2 * t * b * R := by dsimp [R]; positivity
    linarith only [hCost, hnon]
  have hCube := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀.le ht.2 3) (by positivity : 0 ≤ 2 * b ^ 2)
  have hFirst : (periodHeat4Real L t (x - y) - euclideanHeat4 t (x - y)) * Real.exp (A * L * t) ≤ K1 * E := by
    calc
      _ ≤ K1 * Real.exp (-(L ^ 2) / (32 * t)) * Real.exp (A * L * t) :=
        mul_le_mul_of_nonneg_right hImage' (Real.exp_nonneg _)
      _ = K1 * Real.exp (-(L ^ 2) / (32 * t) + A * L * t) := by rw [Real.exp_add, mul_assoc]
      _ ≤ _ := by
        change K1 * Real.exp (-(L ^ 2) / (32 * t) + A * L * t) ≤ K1 * Real.exp (d * L - c * L ^ 2)
        apply mul_le_mul_of_nonneg_left _ hK1
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ -(c * L ^ 2) + d * L := add_le_add hPow1 hCost1
          _ = _ := by ring
  have hSecond : 64 * euclideanHeat4 t (x - y) *
      Real.exp (2 * t * (A * L) + 2 * t * b * R + 2 * b ^ 2 * t ^ 3 - R ^ 2 / (4 * t)) ≤ K2 * E := by
    have hArg : 2 * t * (A * L) + 2 * t * b * R + 2 * b ^ 2 * t ^ 3 - R ^ 2 / (4 * t) ≤
        2 * b ^ 2 * T ^ 3 + (d * L - c * L ^ 2) := by
      rw [sub_eq_add_neg]
      exact (add_le_add (add_le_add hCost hCube) hPow2).trans_eq (by ring)
    calc
      _ ≤ (64 * H) * Real.exp (2 * b ^ 2 * T ^ 3 + (d * L - c * L ^ 2)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (euclideanHeat4_bound_time hτ ht.1 _) (by norm_num))
          (Real.exp_le_exp.mpr hArg) (Real.exp_nonneg _) (by dsimp [H]; positivity)
      _ = _ := by rw [Real.exp_add]; dsimp [K2, E]; ring
  have hAgree (z : Space4) (hz : ‖z‖ < R + R) : U (torusProjection4 L z) = V z :=
    hEq z (by simpa only [R, show L / 16 + L / 16 = L / 8 by ring] using hz)
  calc
    _ ≤ _ := bridgeDysonKernel_linear_winding_box_error U V hUm hVm hAL hb (by dsimp [R]; positivity)
      ht₀ hU hV hAgree x y hx hy
    _ ≤ K1 * E + K2 * E := add_le_add hFirst hSecond
    _ = (K1 + K2) * E := by rw [add_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_two, E] using hAbsorb) (add_nonneg hK1 hK2)

/-- Full weighted spatial error for the actual unbounded Euclidean
potential, including both the inner-box and exterior scales. -/
theorem bridgeTransferWeightedDifference_spatial {A b α p τ T : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hα : 0 < α) (hp : 1 < p) (hτ : 0 < τ) (hT : 0 < T) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (U : PAMTorus L → ℂ) (V : Space4 → ℂ), Measurable U → Measurable V →
        (∀ z, ‖U z‖ ≤ A * L) → (∀ z, ‖V z‖ ≤ A * L + b * ‖z‖) →
        (∀ z, ‖z‖ < L / 8 → U (torusProjection4 L z) = V z) →
        ∀ t ∈ Icc τ T,
          (∫⁻ z, bridgeTransferWeightedDifference α p U V t z ∂(volume : Measure Space4).prod volume) ≤
            C * (ENNReal.ofReal (Real.exp (-c * L ^ 2)) + ENNReal.ofReal (Real.exp (-c * L ^ p))) := by
  obtain ⟨Ci, ci, hCi, hci, hInner⟩ := bridgeLinearInterior_pointwise hA hb hτ hT
  obtain ⟨Ce, hCe, ce, hce, hExt⟩ := bridgeTransferWeightedDifference_exterior hA hb hα hp hτ hT
  let w (x : Space4) := ENNReal.ofReal (wholeGaussianWeight α p x)
  have hw : Measurable w := (wholeGaussianWeight_measurable α (by linarith)).ennreal_ofReal
  let B := ∫⁻ x, w x
  have hB : B < ∞ := by
    dsimp [B, w]
    rw [← ofReal_integral_eq_lintegral_ofReal (wholeGaussianWeight_integrable hα hp.le)
      (Eventually.of_forall (wholeGaussianWeight_nonneg α p))]
    exact ENNReal.ofReal_lt_top
  let C1 := ENNReal.ofReal Ci * B ^ 2
  let C := C1 + Ce
  let c := min ci ce
  have hC : C < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hB), hCe⟩
  have hc : 0 < c := lt_min hci hce
  refine ⟨C, hC, c, hc, ?_⟩
  filter_upwards [hInner, hExt, eventually_ge_atTop (1 : ℝ)] with L hi he hL
  intro U V hUm hVm hU hV hEq t ht
  let I := {x : Space4 | ‖x‖ ≤ L / 16}
  let S := {z : Space4 × Space4 | L / 16 < ‖z.1‖ ∨ L / 16 < ‖z.2‖}
  let F := bridgeTransferWeightedDifference α p U V t
  let e := ENNReal.ofReal (Real.exp (-ci * L ^ 2))
  have hCover : (I ×ˢ I) ∪ S = univ := by
    ext z
    refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
    by_cases hx : ‖z.1‖ ≤ L / 16
    · by_cases hy : ‖z.2‖ ≤ L / 16
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr (Or.inr (lt_of_not_ge hy))
    · exact Or.inr (Or.inl (lt_of_not_ge hx))
  have hI : (∫⁻ z in I ×ˢ I, F z ∂(volume : Measure Space4).prod volume) ≤ C1 * e := by
    have hPoint (z : Space4 × Space4) (hz : z ∈ I ×ˢ I) :
        F z ≤ (ENNReal.ofReal Ci * e) * (w z.1 * w z.2) := by
      change w z.1 * w z.2 * _ ≤ _
      have h := ENNReal.ofReal_le_ofReal (hi U V hUm hVm hU hV hEq t ht z.1 z.2 hz.1 hz.2)
      rw [ENNReal.ofReal_mul hCi] at h
      exact (mul_le_mul_left' h (w z.1 * w z.2)).trans_eq (by dsimp [C1, e]; ac_rfl)
    calc
      _ ≤ ∫⁻ z in I ×ˢ I, (ENNReal.ofReal Ci * e) * (w z.1 * w z.2) ∂(volume : Measure Space4).prod volume := by
        apply setLIntegral_mono' ((measurableSet_le measurable_id.norm measurable_const).prod
          (measurableSet_le measurable_id.norm measurable_const))
        intro z hz
        exact hPoint z hz
      _ ≤ ∫⁻ z, (ENNReal.ofReal Ci * e) * (w z.1 * w z.2) ∂(volume : Measure Space4).prod volume :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by
        have hMeas : Measurable (fun z : Space4 × Space4 => w z.1 * w z.2) :=
          (hw.comp measurable_fst).mul (hw.comp measurable_snd)
        rw [lintegral_const_mul _ hMeas, lintegral_prod_mul hw.aemeasurable hw.aemeasurable]
        dsimp [C1, B]
        rw [pow_two]
        ac_rfl
  have hC1 : C1 ≤ C := le_add_right le_rfl
  have hC2 : Ce ≤ C := le_add_left le_rfl
  have e1 : e ≤ ENNReal.ofReal (Real.exp (-c * L ^ 2)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ci ce)) (sq_nonneg L)))
  have e2 : ENNReal.ofReal (Real.exp (-ce * L ^ p)) ≤ ENNReal.ofReal (Real.exp (-c * L ^ p)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_right ci ce)) (Real.rpow_nonneg (zero_le_one.trans hL) _)))
  calc
    _ = ∫⁻ z in (I ×ˢ I) ∪ S, F z ∂(volume : Measure Space4).prod volume := by rw [hCover, Measure.restrict_univ]
    _ ≤ (∫⁻ z in I ×ˢ I, F z ∂(volume : Measure Space4).prod volume) +
      ∫⁻ z in S, F z ∂(volume : Measure Space4).prod volume := lintegral_union_le F _ _
    _ ≤ C1 * e + Ce * ENNReal.ofReal (Real.exp (-ce * L ^ p)) := add_le_add hI (he U V hU hV t ht)
    _ ≤ _ := by rw [mul_add]; exact add_le_add (mul_le_mul' hC1 e1) (mul_le_mul' hC2 e2)

private theorem bridgeGrowingPeriod_rpow {ε : ℝ} (hε : 0 < ε) (q : ℝ) :
    (bridgeGrowingPeriod ε) ^ q = ε ^ (-(2 * q)) := by
  rw [bridgeGrowingPeriod, ← Real.rpow_natCast_mul (inv_nonneg.mpr hε.le),
    Real.inv_rpow hε.le, Real.rpow_neg hε.le]
  norm_num

/-- Growing-period spatial estimate in the two rates of the manuscript. -/
theorem bridgeTransferWeightedDifference_cutoff_scale {A b α p τ T : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hα : 0 < α) (hp : 1 < p) (hτ : 0 < τ) (hT : 0 < T) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (U : PAMTorus (bridgeGrowingPeriod ε) → ℂ) (V : Space4 → ℂ), Measurable U → Measurable V →
        (∀ z, ‖U z‖ ≤ A * bridgeGrowingPeriod ε) → (∀ z, ‖V z‖ ≤ A * bridgeGrowingPeriod ε + b * ‖z‖) →
        (∀ z, ‖z‖ < bridgeGrowingPeriod ε / 8 → U (torusProjection4 (bridgeGrowingPeriod ε) z) = V z) →
        ∀ t ∈ Icc τ T,
          (∫⁻ z, bridgeTransferWeightedDifference α p U V t z ∂(volume : Measure Space4).prod volume) ≤
            C * (ENNReal.ofReal (Real.exp (-c * ε ^ (-(4 : ℝ)))) +
              ENNReal.ofReal (Real.exp (-c * ε ^ (-(2 * p))))) := by
  obtain ⟨C, hC, c, hc, hError⟩ := bridgeTransferWeightedDifference_spatial hA hb hα hp hτ hT
  refine ⟨C, hC, c, hc, ?_⟩
  filter_upwards [bridgeGrowingPeriod_tendsto.eventually hError, self_mem_nhdsWithin] with ε hBound hε
  intro U V hUm hVm hU hV hEq t ht
  have hε₀ : 0 < ε := hε
  have hSquare : (bridgeGrowingPeriod ε) ^ 2 = ε ^ (-(4 : ℝ)) := by
    rw [← Real.rpow_natCast (bridgeGrowingPeriod ε) 2, bridgeGrowingPeriod_rpow hε₀]
    norm_num
  simpa only [hSquare, bridgeGrowingPeriod_rpow hε₀ p] using hBound U V hUm hVm hU hV hEq t ht

abbrev BridgeTransferSpaceTime := ℝ × (Space4 × Space4)

/-- Positive-time representative of the spatially weighted complex error. -/
def bridgeTransferWeightedKernelPositive {L : ℝ} (α p : ℝ) (U : PAMTorus L → ℂ) (V : Space4 → ℂ)
    (z : BridgeTransferSpaceTime) : ℂ :=
  (wholeGaussianWeight α p z.2.1 * wholeGaussianWeight α p z.2.2) •
    (bridgeDysonKernelPositive (periodMeasure4 L) (periodicHeatTransition L) (U ∘ torusProjection4 L) z -
      bridgeDysonKernelPositive volume euclideanHeatTransition V z)

def bridgeTransferWeightedCutoff {L : ℝ} (α p : ℝ) (χ : ℝ → ℝ) (U : PAMTorus L → ℂ) (V : Space4 → ℂ)
    (z : BridgeTransferSpaceTime) : ℂ := χ z.1 • bridgeTransferWeightedKernelPositive α p U V z

private theorem bridgeTransferWeightedKernelPositive_measurable {L : ℝ} [hL : Fact (0 < L)]
    (α : ℝ) {p : ℝ} (hp : 0 ≤ p) (U : PAMTorus L → ℂ) (V : Space4 → ℂ) (hUm : Measurable U) (hVm : Measurable V)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hU : ∀ z, ‖U z‖ ≤ a) (hV : ∀ z, ‖V z‖ ≤ a + b * ‖z‖) :
    Measurable (bridgeTransferWeightedKernelPositive α p U V) := by
  letI := periodMeasure4_finite hL.out
  have hP := bridgeDysonKernelPositive_joint_measurable (periodMeasure4 L) (periodicHeatTransition L)
    (periodicHeatTransition_joint_measurable L) (U ∘ torusProjection4 L)
    (hUm.comp (torusProjection4_measurePreserving L).measurable)
    (fun ht x y => (periodic_bridgeDysonTerm_norm_summable hL.out _ ha (fun z => hU _) ht x y).of_norm)
  have hE := bridgeDysonKernelPositive_joint_measurable volume euclideanHeatTransition
    euclideanHeatTransition_joint_measurable V hVm
    (fun ht x y => (euclidean_bridgeDysonTerm_linear_norm_summable V ha hb ht hV x y).of_norm)
  have hW := wholeGaussianWeight_measurable α hp
  exact ((hW.comp (measurable_fst.comp measurable_snd)).mul (hW.comp (measurable_snd.comp measurable_snd))).smul
    (hP.sub hE)

private theorem bridgeTransfer_weightedKernelPositive_norm {L : ℝ} (α p : ℝ) (U : PAMTorus L → ℂ)
    (V : Space4 → ℂ) {t : ℝ} (ht : 0 < t) (z : Space4 × Space4) :
    ENNReal.ofReal ‖bridgeTransferWeightedKernelPositive α p U V (t, z)‖ = bridgeTransferWeightedDifference α p U V t z := by
  unfold bridgeTransferWeightedKernelPositive bridgeTransferWeightedDifference
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (wholeGaussianWeight_nonneg _ _ _) (wholeGaussianWeight_nonneg _ _ _)),
    ENNReal.ofReal_mul (mul_nonneg (wholeGaussianWeight_nonneg _ _ _) (wholeGaussianWeight_nonneg _ _ _)),
    ENNReal.ofReal_mul (wholeGaussianWeight_nonneg _ _ _)]
  simp only [bridgeDysonKernelPositive, if_pos ht]

/-- The full time-localized weighted error belongs to `L¹` with the two
Gaussian and stretched-exponential rates, for the actual unbounded model. -/
theorem bridgeTransferWeightedCutoff_L1_bound {A b α p τ T : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hα : 0 < α) (hp : 1 < p) (hτ : 0 < τ) (hT : 0 < T)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hχI : Integrable χ) (hSupport : ∀ t, t ∉ Icc τ T → χ t = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (U : PAMTorus (bridgeGrowingPeriod ε) → ℂ) (V : Space4 → ℂ), Measurable U → Measurable V →
        (∀ z, ‖U z‖ ≤ A * bridgeGrowingPeriod ε) → (∀ z, ‖V z‖ ≤ A * bridgeGrowingPeriod ε + b * ‖z‖) →
        (∀ z, ‖z‖ < bridgeGrowingPeriod ε / 8 → U (torusProjection4 (bridgeGrowingPeriod ε) z) = V z) →
          Integrable (bridgeTransferWeightedCutoff α p χ U V) ∧
          (∫ z, ‖bridgeTransferWeightedCutoff α p χ U V z‖) ≤
            C * (Real.exp (-c * ε ^ (-(4 : ℝ))) + Real.exp (-c * ε ^ (-(2 * p)))) := by
  obtain ⟨K, hK, c, hc, hError⟩ := bridgeTransferWeightedDifference_cutoff_scale hA hb hα hp hτ hT
  let C := K.toReal * (∫ t, |χ t|)
  have hInt : Integrable (fun t => |χ t|) := by simpa only [Real.norm_eq_abs] using hχI.norm
  have hMass : (∫⁻ t, ENNReal.ofReal |χ t|) = ENNReal.ofReal (∫ t, |χ t|) :=
    (ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => abs_nonneg _)).symm
  have hMass₀ : 0 ≤ ∫ t, |χ t| := integral_nonneg (fun _ => abs_nonneg _)
  refine ⟨C, by dsimp [C]; positivity, c, hc, ?_⟩
  filter_upwards [hError, self_mem_nhdsWithin] with ε hBound hε
  intro U V hUm hVm hU hV hEq
  let L := bridgeGrowingPeriod ε
  have hL : 0 < L := bridgeGrowingPeriod_pos hε
  letI : Fact (0 < L) := ⟨hL⟩
  let B := bridgeTransferWeightedKernelPositive α p U V
  let F := bridgeTransferWeightedCutoff α p χ U V
  let χ₀ (t : ℝ) := ENNReal.ofReal |χ t|
  let e1 := Real.exp (-c * ε ^ (-(4 : ℝ)))
  let e2 := Real.exp (-c * ε ^ (-(2 * p)))
  let D := K * (ENNReal.ofReal e1 + ENNReal.ofReal e2)
  have hD : D < ∞ := ENNReal.mul_lt_top hK (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  have hχ₀ : Measurable χ₀ := (continuous_abs.measurable.comp hχ).ennreal_ofReal
  have hB : Measurable B := bridgeTransferWeightedKernelPositive_measurable α (by linarith) U V hUm hVm
    (mul_nonneg hA hL.le) hb hU hV
  have hF : Measurable F := (hχ.comp measurable_fst).smul hB
  have hEqNorm (z : BridgeTransferSpaceTime) : ENNReal.ofReal ‖F z‖ = χ₀ z.1 * ENNReal.ofReal ‖B z‖ := by
    change ENNReal.ofReal ‖χ z.1 • B z‖ = _
    rw [norm_smul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _)]
  have hRow (t : ℝ) (ht : χ₀ t ≠ 0) :
      (∫⁻ z, ENNReal.ofReal ‖B (t, z)‖ ∂(volume : Measure Space4).prod volume) ≤ D := by
    have htI : t ∈ Icc τ T := by by_contra hn; exact ht (by simp [χ₀, hSupport t hn])
    dsimp only [B]
    simp_rw [bridgeTransfer_weightedKernelPositive_norm α p U V (hτ.trans_le htI.1)]
    exact hBound U V hUm hVm hU hV hEq t htI
  have hL1 : (∫⁻ z, ENNReal.ofReal ‖F z‖) ≤ D * ENNReal.ofReal (∫ t, |χ t|) := by
    simp_rw [hEqNorm, ← hMass]
    exact cutoff_spatial_integral (volume : Measure ℝ) (fun z => ENNReal.ofReal ‖B z‖)
      hB.norm.ennreal_ofReal χ₀ hχ₀ D hRow
  have hFin : D * ENNReal.ofReal (∫ t, |χ t|) < ∞ := ENNReal.mul_lt_top hD ENNReal.ofReal_lt_top
  have hFI : Integrable F := ⟨hF.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_enorm]
    simp_rw [← ofReal_norm_eq_enorm]
    exact hL1.trans_lt hFin⟩
  refine ⟨hFI, ?_⟩
  have h := ENNReal.toReal_mono hFin.ne hL1
  rw [← ofReal_integral_eq_lintegral_ofReal hFI.norm (Eventually.of_forall fun _ => norm_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => norm_nonneg _)), ENNReal.toReal_mul, ENNReal.toReal_ofReal hMass₀,
    show D = K * (ENNReal.ofReal e1 + ENNReal.ofReal e2) from rfl, ENNReal.toReal_mul,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h
  simpa only [C, e1, e2, mul_assoc, mul_comm, mul_left_comm] using h

end PAM4D
