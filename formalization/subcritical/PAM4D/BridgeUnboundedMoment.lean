import PAM4D.BridgeDysonAsymptotic

/-! Exponential moments of Euclidean bridge observations for linear envelopes. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

private theorem space4_norm_sq_le_squareSum (x : Space4) : ‖x‖ ^ 2 ≤ squareSum x := by
  have hnorm : ‖x‖ ≤ Real.sqrt (squareSum x) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro j
    have h := Finset.single_le_sum (f := fun i : Fin 4 => (x i) ^ 2)
      (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
    simpa only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs, squareSum] using Real.sqrt_le_sqrt h
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt (squareSum_nonneg _))

private theorem euclideanHeat4_exp_norm_tail_point {q a R : ℝ} (hq : 0 < q) (ha : 0 ≤ a) (hR : 0 ≤ R)
    (z m : Space4) (hz : R ≤ ‖z - m‖) :
    Real.exp (a * ‖z‖) * euclideanHeat4 q (z - m) ≤
      (16 * Real.exp (a * ‖m‖ + 2 * a ^ 2 * q - R ^ 2 / (16 * q))) * euclideanHeat4 (4 * q) (z - m) := by
  let w := z - m
  let S := squareSum w
  have hS : ‖w‖ ^ 2 ≤ S := space4_norm_sq_le_squareSum w
  have htail : R ^ 2 ≤ S := (pow_le_pow_left₀ hR hz 2).trans hS
  have hnorm : ‖z‖ ≤ ‖w‖ + ‖m‖ := by
    simpa only [w, sub_add_cancel] using norm_add_le (z - m) m
  have hYoung : a * ‖w‖ - S / (8 * q) ≤ 2 * a ^ 2 * q := by
    have h₁ : a * ‖w‖ ≤ (16 * a ^ 2 * q ^ 2 + S) / (8 * q) :=
      (le_div_iff₀ (show 0 < 8 * q by positivity)).mpr (by nlinarith only [sq_nonneg (‖w‖ - 4 * a * q), hS])
    have h₂ : (16 * a ^ 2 * q ^ 2 + S) / (8 * q) = 2 * a ^ 2 * q + S / (8 * q) := by
      field_simp [hq.ne']
      ring
    linarith only [h₁, h₂]
  have hTail' : -(S / (16 * q)) ≤ -(R ^ 2 / (16 * q)) :=
    neg_le_neg (div_le_div_of_nonneg_right htail (by positivity))
  have hArg : a * ‖z‖ + -S / (4 * q) ≤
      (a * ‖m‖ + 2 * a ^ 2 * q - R ^ 2 / (16 * q)) + -S / (4 * (4 * q)) := by
    have hL := mul_le_mul_of_nonneg_left hnorm ha
    rw [mul_add] at hL
    linarith only [hL, hYoung, hTail',
      show -S / (4 * q) = -(S / (8 * q)) - S / (16 * q) - S / (16 * q) by ring,
      show -S / (4 * (4 * q)) = -(S / (16 * q)) by ring]
  have hCoeff : ((4 * Real.pi * q) ^ 2)⁻¹ = 16 * ((4 * Real.pi * (4 * q)) ^ 2)⁻¹ := by
    field_simp [hq.ne', Real.pi_pos.ne']
    ring
  change Real.exp (a * ‖z‖) * ( ((4 * Real.pi * q) ^ 2)⁻¹ * Real.exp (-S / (4 * q))) ≤
    (16 * Real.exp (a * ‖m‖ + 2 * a ^ 2 * q - R ^ 2 / (16 * q))) *
      (((4 * Real.pi * (4 * q)) ^ 2)⁻¹ * Real.exp (-S / (4 * (4 * q))))
  rw [hCoeff]
  calc
    _ = (16 * ((4 * Real.pi * (4 * q)) ^ 2)⁻¹) * Real.exp (a * ‖z‖ + -S / (4 * q)) := by
      rw [Real.exp_add]
      ring
    _ ≤ (16 * ((4 * Real.pi * (4 * q)) ^ 2)⁻¹) *
        Real.exp ((a * ‖m‖ + 2 * a ^ 2 * q - R ^ 2 / (16 * q)) + -S / (4 * (4 * q))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hArg) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

private theorem shifted_heat_lintegral_one {v : ℝ} (hv : 0 < v) (m : Space4) :
    (∫⁻ z, ENNReal.ofReal (euclideanHeat4 v (z - m))) = 1 := by
  calc
    _ = ∫⁻ z, ENNReal.ofReal (euclideanHeat4 v z) := by
      simpa only [sub_eq_add_neg] using lintegral_add_right_eq_self
        (fun z : Space4 => ENNReal.ofReal (euclideanHeat4 v z)) (-m)
    _ = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (euclideanHeat4_integrable hv)
        (.of_forall fun _ => euclideanHeat4_nonneg _ _), euclideanHeat4_integral hv, ENNReal.ofReal_one]

/-- Heat-weighted exponential tail for a single bridge observation. -/
theorem euclideanHeatBridge_exp_norm_tail {s t a R : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ha : 0 ≤ a) (hR : 0 ≤ R) (x y : Space4) :
    (∫⁻ z in {z | R ≤ ‖z - bridgeIntermediateMean s t x y‖},
      ENNReal.ofReal (Real.exp (a * ‖z‖)) * (euclideanHeatTransition s x z * euclideanHeatTransition t z y)) ≤
      ENNReal.ofReal (16 * Real.exp (a * ‖bridgeIntermediateMean s t x y‖ +
        2 * a ^ 2 * (s * t / (s + t)) - R ^ 2 / (16 * (s * t / (s + t))))) *
        euclideanHeatTransition (s + t) x y := by
  let q := s * t / (s + t)
  let m := bridgeIntermediateMean s t x y
  let c := 16 * Real.exp (a * ‖m‖ + 2 * a ^ 2 * q - R ^ 2 / (16 * q))
  have hq : 0 < q := by dsimp [q]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let E := {z : Space4 | R ≤ ‖z - m‖}
  have hE : MeasurableSet E := measurableSet_le measurable_const (measurable_id.sub_const m).norm
  have hP : Measurable (fun z => ENNReal.ofReal (euclideanHeat4 (4 * q) (z - m))) :=
    ((euclideanHeat4_measurable (4 * q)).comp (measurable_id.sub_const m)).ennreal_ofReal
  change (∫⁻ z in E, _) ≤ ENNReal.ofReal c * _
  calc
    _ ≤ ∫⁻ z in E, (ENNReal.ofReal c * euclideanHeatTransition (s + t) x y) *
        ENNReal.ofReal (euclideanHeat4 (4 * q) (z - m)) := by
      apply setLIntegral_mono' hE
      intro z hz
      simp only [euclideanHeatTransition, ← ENNReal.ofReal_mul (euclideanHeat4_nonneg s _),
        euclideanHeat4_bridge_product hs ht, ENNReal.ofReal_mul (euclideanHeat4_nonneg (s + t) _)]
      have h := ENNReal.ofReal_le_ofReal (euclideanHeat4_exp_norm_tail_point hq ha hR z m hz)
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_mul hc] at h
      simpa only [mul_left_comm, mul_assoc, mul_comm] using
        mul_le_mul_left' h (ENNReal.ofReal (euclideanHeat4 (s + t) (x - y)))
    _ ≤ ∫⁻ z, (ENNReal.ofReal c * euclideanHeatTransition (s + t) x y) *
        ENNReal.ofReal (euclideanHeat4 (4 * q) (z - m)) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by rw [lintegral_const_mul _ hP, shifted_heat_lintegral_one (by positivity), mul_one]

private theorem bridgeIntermediateMean_norm_le {s t r : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : Space4) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖bridgeIntermediateMean s t x y‖ ≤ r := by
  have hst := add_pos hs ht
  change ‖(t / (s + t)) • x + (s / (s + t)) • y‖ ≤ r
  calc
    _ ≤ ‖(t / (s + t)) • x‖ + ‖(s / (s + t)) • y‖ := norm_add_le _ _
    _ ≤ (t / (s + t)) * r + (s / (s + t)) * r := by
      simp only [norm_smul, Real.norm_of_nonneg (div_nonneg ht.le hst.le),
        Real.norm_of_nonneg (div_nonneg hs.le hst.le)]
      exact add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
        (mul_le_mul_of_nonneg_left hy (by positivity))
    _ = _ := by field_simp [hst.ne']; ring

private theorem bridgeHeatTime_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    s * t / (s + t) ≤ (s + t) / 4 :=
  (div_le_iff₀ (add_pos hs ht)).mpr (by nlinarith only [sq_nonneg (s - t)])

private theorem bridge_exp_budget {s t a R r : ℝ} (hs : 0 < s) (ht : 0 < t) (ha : 0 ≤ a)
    (x y : Space4) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    a * ‖bridgeIntermediateMean s t x y‖ + 2 * a ^ 2 * (s * t / (s + t)) - R ^ 2 / (16 * (s * t / (s + t))) ≤
      a * r + a ^ 2 * (s + t) / 2 - R ^ 2 / (4 * (s + t)) := by
  have hMean := mul_le_mul_of_nonneg_left (bridgeIntermediateMean_norm_le hs ht x y hx hy) ha
  have hHeat := mul_le_mul_of_nonneg_left (bridgeHeatTime_le hs ht) (by positivity : 0 ≤ 2 * a ^ 2)
  have hDen : 16 * (s * t / (s + t)) ≤ 4 * (s + t) := by linarith only [bridgeHeatTime_le hs ht]
  have hTail := div_le_div_of_nonneg_left (sq_nonneg R)
    (by positivity : 0 < 16 * (s * t / (s + t))) hDen
  linarith only [hMean, hHeat, hTail]

/-- Uniform one-slot exponential moment for endpoint radius `r`. -/
theorem euclideanHeatBridge_exp_norm_moment {s t a r : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ha : 0 ≤ a) (x y : Space4) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (a * ‖z‖)) *
      (euclideanHeatTransition s x z * euclideanHeatTransition t z y)) ≤
      ENNReal.ofReal (16 * Real.exp (a * r + a ^ 2 * (s + t) / 2)) * euclideanHeatTransition (s + t) x y := by
  have h := euclideanHeatBridge_exp_norm_tail hs ht ha (le_rfl : (0 : ℝ) ≤ 0) x y
  have hu : {z : Space4 | 0 ≤ ‖z - bridgeIntermediateMean s t x y‖} = univ := by ext z; simp
  rw [hu, setLIntegral_univ] at h
  apply h.trans
  apply mul_le_mul_right'
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, sub_zero] using
    (bridge_exp_budget (R := 0) hs ht ha x y hx hy)

/-- Uniform one-slot exponential moment restricted to the exterior of the
larger box. The positive weight retains a Gaussian exit factor. -/
theorem euclideanHeatBridge_exp_norm_outside_cube {s t a r R : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ha : 0 ≤ a) (hR : 0 ≤ R) (x y : Space4) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    (∫⁻ z in {z : Space4 | r + R ≤ ‖z‖}, ENNReal.ofReal (Real.exp (a * ‖z‖)) *
      (euclideanHeatTransition s x z * euclideanHeatTransition t z y)) ≤
      ENNReal.ofReal (16 * Real.exp (a * r + a ^ 2 * (s + t) / 2 - R ^ 2 / (4 * (s + t)))) *
        euclideanHeatTransition (s + t) x y := by
  let m := bridgeIntermediateMean s t x y
  have hSub : {z : Space4 | r + R ≤ ‖z‖} ⊆ {z : Space4 | R ≤ ‖z - m‖} := by
    intro z hz
    change r + R ≤ ‖z‖ at hz
    change R ≤ ‖z - m‖
    have h := norm_add_le (z - m) m
    rw [sub_add_cancel] at h
    linarith only [hz, h, bridgeIntermediateMean_norm_le hs ht x y hx hy]
  refine (lintegral_mono' (Measure.restrict_mono hSub le_rfl) le_rfl).trans ?_
  refine (euclideanHeatBridge_exp_norm_tail hs ht ha hR x y).trans ?_
  apply mul_le_mul_right'
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.exp_le_exp.mpr (bridge_exp_budget hs ht ha x y hx hy)

/-- Sum a nonnegative observable over all the intermediate bridge slots. -/
def bridgeSlotTotal {X : Type*} (F : X → ℝ≥0∞) : (n : ℕ) → BridgeCoordinates X n → ℝ≥0∞
  | 0, _ => 0
  | n + 1, z => F z.1 + bridgeSlotTotal F n z.2

theorem bridgeSlotTotal_measurable {X : Type*} [MeasurableSpace X] {F : X → ℝ≥0∞}
    (hF : Measurable F) (n : ℕ) : Measurable (bridgeSlotTotal F n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (hF.comp measurable_fst).add (ih.comp measurable_snd)

private theorem bridgeFirstObservation_lintegral {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (p : ℝ → X → X → ℝ≥0∞) (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (hSem : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y, (∫⁻ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    (F : X → ℝ≥0∞) (hF : Measurable F) (n : ℕ) (g : Fin (n + 2) → ℝ)
    (hg : ∀ j, 0 < g j) (x y : X) :
    (∫⁻ z : BridgeCoordinates X (n + 1), F z.1 ∂finiteBridgeMeasure μ p (n + 1) g x y) =
      (∫⁻ z, F z * (p (g 0) x z * p (∑ j : Fin (n + 1), g j.succ) z y) ∂μ) /
        p (∑ j, g j) x y := by
  let θ := (p (∑ j, g j) x y)⁻¹
  let tail : Fin (n + 1) → ℝ := fun j => g j.succ
  let G (z : X × BridgeCoordinates X n) := (F z.1 * (p (g 0) x z.1 * bridgeChain p n tail z.1 y z.2)) * θ
  have hD := finiteBridgeDensity_measurable p hp (n + 1) g x y
  have hMeas : Measurable (fun z : BridgeCoordinates X (n + 1) => F z.1) := hF.comp measurable_fst
  rw [finiteBridgeMeasure, lintegral_withDensity_eq_lintegral_mul _ hD hMeas]
  simp only [Pi.mul_apply]
  have hChain : Measurable (fun z => bridgeChain p (n + 1) g x y z) :=
    (bridgeChain_measurable p hp (n + 1) g).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hG : Measurable G := (hMeas.mul hChain).mul measurable_const
  have hProd : (∫⁻ z : BridgeCoordinates X (n + 1), finiteBridgeDensity p (n + 1) g x y z *
      F z.1 ∂bridgeReference μ (n + 1)) = ∫⁻ z, G z ∂μ.prod (bridgeReference μ n) := by
    apply lintegral_congr
    intro z
    simp only [finiteBridgeDensity, div_eq_mul_inv, bridgeChain, G, θ, tail]
    ac_rfl
  rw [hProd, lintegral_prod _ hG.aemeasurable]
  calc
    _ = ∫⁻ z, F z * (p (g 0) x z * p (∑ j, tail j) z y) * θ ∂μ := by
      apply lintegral_congr
      intro z
      have hTail : Measurable (fun q => bridgeChain p n tail z y q) :=
        (bridgeChain_measurable p hp n tail).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      dsimp only [G]
      rw [lintegral_mul_const _ (hTail.const_mul _ |>.const_mul _), lintegral_const_mul _ (hTail.const_mul _),
        lintegral_const_mul _ hTail, bridgeChain_integral μ p hp hSem n tail (fun j => hg j.succ) z y]
    _ = _ := by
      have hMass : Measurable (fun z => F z * (p (g 0) x z * p (∑ j, tail j) z y)) :=
        hF.mul (((hp (g 0)).comp measurable_prodMk_left).mul ((hp (∑ j, tail j)).comp measurable_prodMk_right))
      change (∫⁻ z, F z * (p (g 0) x z * p (∑ j, tail j) z y) * θ ∂μ) =
        (∫⁻ z, F z * (p (g 0) x z * p (∑ j, tail j) z y) ∂μ) * θ
      exact lintegral_mul_const θ hMass

theorem euclidean_bridgeSlotTotal_lintegral_le (F : Space4 → ℝ≥0∞) (hF : Measurable F)
    (n : ℕ) (g : Fin (n + 1) → ℝ) (hg : ∀ j, 0 < g j) {T : ℝ} (hT : 0 < T)
    (hTotal : (∑ j, g j) = T) (x y : Space4) {C : ℝ≥0∞}
    (hTest : ∀ {s t : ℝ}, 0 < s → 0 < t → s + t = T →
      (∫⁻ z, F z * (euclideanHeatTransition s x z * euclideanHeatTransition t z y)) ≤ C * euclideanHeatTransition T x y) :
    (∫⁻ z, bridgeSlotTotal F n z ∂finiteBridgeMeasure volume euclideanHeatTransition n g x y) ≤ (n : ℝ≥0∞) * C := by
  induction n with
  | zero => simp [bridgeSlotTotal]
  | succ n ih =>
    have hMeas : Measurable (fun z : BridgeCoordinates Space4 (n + 1) => F z.1) := hF.comp measurable_fst
    have hFirst : (∫⁻ z : BridgeCoordinates Space4 (n + 1), F z.1
        ∂finiteBridgeMeasure volume euclideanHeatTransition (n + 1) g x y) ≤ C := by
      rw [bridgeFirstObservation_lintegral volume euclideanHeatTransition euclideanHeatTransition_measurable
        euclideanHeatTransition_semigroup F hF n g hg x y, hTotal]
      have ht : 0 < ∑ j : Fin (n + 1), g j.succ := Finset.sum_pos (fun j _ => hg j.succ) Finset.univ_nonempty
      have hSum : g 0 + (∑ j : Fin (n + 1), g j.succ) = T := by rwa [Fin.sum_univ_succ] at hTotal
      refine (ENNReal.div_le_div_right (hTest (hg 0) ht hSum) _).trans_eq ?_
      exact ENNReal.mul_div_cancel_right (euclideanHeatTransition_pos hT x y).ne'
        (euclideanHeatTransition_lt_top T x y).ne
    simp only [bridgeSlotTotal, lintegral_add_left hMeas]
    cases n with
    | zero => simpa [bridgeSlotTotal] using hFirst
    | succ n =>
      have hTail : Measurable (Prod.snd : BridgeCoordinates Space4 (n + 2) → BridgeCoordinates Space4 (n + 1)) :=
        measurable_snd
      change (∫⁻ z : BridgeCoordinates Space4 (n + 2), F z.1 ∂finiteBridgeMeasure volume euclideanHeatTransition (n + 2) g x y) +
        (∫⁻ z : Space4 × BridgeCoordinates Space4 (n + 1), bridgeSlotTotal F (n + 1) (Prod.snd z)
          ∂finiteBridgeMeasure volume euclideanHeatTransition (n + 2) g x y) ≤ _
      rw [← lintegral_map (bridgeSlotTotal_measurable hF (n + 1)) hTail,
        finiteBridgeMeasure_merge_first volume euclideanHeatTransition euclideanHeatTransition_measurable
          euclideanHeatTransition_semigroup n g (hg 0) (hg 1) x y]
      have hMerge : ∀ j, 0 < mergeFirstBridgeTimes g j := by
        intro j
        refine Fin.cases (add_pos (hg 0) (hg 1)) (fun k => hg k.succ.succ) j
      have hTail' := ih _ hMerge ((mergeFirstBridgeTimes_sum g).trans hTotal)
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add hFirst hTail').trans_eq (add_comm _ _)

theorem euclidean_bridgeSlotTotal_exp_norm_moment {a r T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (n : ℕ) (g : Fin (n + 1) → ℝ) (hg : ∀ j, 0 < g j) (hTotal : (∑ j, g j) = T)
    (x y : Space4) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    (∫⁻ z, bridgeSlotTotal (fun w : Space4 => ENNReal.ofReal (Real.exp (a * ‖w‖))) n z
      ∂finiteBridgeMeasure volume euclideanHeatTransition n g x y) ≤
      (n : ℝ≥0∞) * ENNReal.ofReal (16 * Real.exp (a * r + a ^ 2 * T / 2)) := by
  apply euclidean_bridgeSlotTotal_lintegral_le _ ((measurable_const.mul measurable_id.norm).exp.ennreal_ofReal)
    n g hg hT hTotal x y
  intro s t hs ht hst
  simpa only [hst] using euclideanHeatBridge_exp_norm_moment hs ht ha x y hx hy

theorem euclidean_bridgeSlotTotal_exp_norm_outside_cube {a r R T : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) (hT : 0 < T)
    (n : ℕ) (g : Fin (n + 1) → ℝ) (hg : ∀ j, 0 < g j) (hTotal : (∑ j, g j) = T)
    (x y : Space4) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    (∫⁻ z, bridgeSlotTotal ({w : Space4 | r + R ≤ ‖w‖}.indicator
      (fun w => ENNReal.ofReal (Real.exp (a * ‖w‖)))) n z
      ∂finiteBridgeMeasure volume euclideanHeatTransition n g x y) ≤
      (n : ℝ≥0∞) * ENNReal.ofReal (16 * Real.exp (a * r + a ^ 2 * T / 2 - R ^ 2 / (4 * T))) := by
  let E := {w : Space4 | r + R ≤ ‖w‖}
  have hE : MeasurableSet E := measurableSet_le measurable_const measurable_id.norm
  apply euclidean_bridgeSlotTotal_lintegral_le _
    ((measurable_const.mul measurable_id.norm).exp.ennreal_ofReal.indicator hE) n g hg hT hTotal x y
  intro s t hs ht hst
  have hInd (z : Space4) :
      E.indicator (fun w => ENNReal.ofReal (Real.exp (a * ‖w‖))) z *
        (euclideanHeatTransition s x z * euclideanHeatTransition t z y) =
      E.indicator (fun w => ENNReal.ofReal (Real.exp (a * ‖w‖)) *
        (euclideanHeatTransition s x w * euclideanHeatTransition t w y)) z := by
    by_cases hz : z ∈ E <;> simp [hz]
  change (∫⁻ z, E.indicator (fun w => ENNReal.ofReal (Real.exp (a * ‖w‖))) z *
    (euclideanHeatTransition s x z * euclideanHeatTransition t z y)) ≤ _
  rw [lintegral_congr hInd, lintegral_indicator hE]
  simpa only [hst] using euclideanHeatBridge_exp_norm_outside_cube hs ht ha hR x y hx hy

private def bridgeSlotRadius : (n : ℕ) → BridgeCoordinates Space4 n → ℝ
  | 0, _ => 0
  | n + 1, z => max ‖z.1‖ (bridgeSlotRadius n z.2)

private theorem bridgeSlotRadius_nonneg (n : ℕ) (z : BridgeCoordinates Space4 n) : 0 ≤ bridgeSlotRadius n z := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact (norm_nonneg z.1).trans (le_max_left _ _)

private theorem bridgeSlotTotal_radius (F : ℝ → ℝ≥0∞) (n : ℕ) (z : BridgeCoordinates Space4 (n + 1)) :
    F (bridgeSlotRadius (n + 1) z) ≤ bridgeSlotTotal (fun w : Space4 => F ‖w‖) (n + 1) z := by
  induction n with
  | zero => simp [bridgeSlotRadius, bridgeSlotTotal, max_eq_left (norm_nonneg z.1)]
  | succ n ih =>
    by_cases hz : bridgeSlotRadius (n + 1) z.2 ≤ ‖z.1‖
    · rw [bridgeSlotRadius, max_eq_left hz, bridgeSlotTotal]
      exact le_add_right le_rfl
    · rw [bridgeSlotRadius, max_eq_right (le_of_not_ge hz), bridgeSlotTotal]
      exact (ih z.2).trans (le_add_left le_rfl)

private theorem bridgeSlotTotal_finite (F : Space4 → ℝ≥0∞) (hF : ∀ z, F z < ∞)
    (n : ℕ) (z : BridgeCoordinates Space4 n) : bridgeSlotTotal F n z < ∞ := by
  induction n with
  | zero => exact ENNReal.zero_lt_top
  | succ n ih => exact ENNReal.add_lt_top.mpr ⟨hF z.1, ih z.2⟩

private theorem bridgePotentialProduct_linear_bound (U : Space4 → ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hU : ∀ z, ‖U z‖ ≤ a + b * ‖z‖) (n : ℕ) (z : BridgeCoordinates Space4 n) :
    ‖bridgePotentialProduct U n z‖ ≤ (a + b * bridgeSlotRadius n z) ^ n := by
  induction n with
  | zero => simp [bridgePotentialProduct]
  | succ n ih =>
    rw [bridgePotentialProduct, norm_mul, pow_succ']
    refine mul_le_mul ((hU z.1).trans ?_) ((ih z.2).trans ?_) (norm_nonneg _) (by
      exact add_nonneg ha (mul_nonneg hb (bridgeSlotRadius_nonneg _ _)))
    · exact add_le_add_left (mul_le_mul_of_nonneg_left (le_max_left _ _) hb) _
    · exact pow_le_pow_left₀ (add_nonneg ha (mul_nonneg hb (bridgeSlotRadius_nonneg _ _)))
        (add_le_add_left (mul_le_mul_of_nonneg_left (le_max_right _ _) hb) _) n

private theorem power_le_exp_factorial {β u : ℝ} (hβ : 0 < β) (hu : 0 ≤ u) (n : ℕ) :
    u ^ n ≤ ((n.factorial : ℝ) / β ^ n) * Real.exp (β * u) := by
  have h := (Real.summable_pow_div_factorial (β * u)).le_tsum n (fun j _ => by positivity)
  have hExp : Real.exp (β * u) = ∑' j : ℕ, (β * u) ^ j / (j.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [← hExp] at h
  calc
    _ = ((n.factorial : ℝ) / β ^ n) * ((β * u) ^ n / (n.factorial : ℝ)) := by
      rw [mul_pow]
      field_simp [hβ.ne', (by positivity : (n.factorial : ℝ) ≠ 0)]
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

private theorem euclidean_bridgePotentialValue_linear_bound (U : Space4 → ℂ) {a b β r T : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 < β) (hT : 0 < T) (hU : ∀ z, ‖U z‖ ≤ a + b * ‖z‖)
    (n : ℕ) (g : Fin (n + 2) → ℝ) (hg : ∀ j, 0 < g j) (hTotal : (∑ j, g j) = T)
    (x y : Space4) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    (Measurable U → Integrable (bridgePotentialProduct U (n + 1))
      (finiteBridgeMeasure volume euclideanHeatTransition (n + 1) g x y)) ∧
    ‖bridgePotentialValue volume euclideanHeatTransition U (n + 1) g x y‖ ≤
      (((n + 1).factorial : ℝ) / β ^ (n + 1) * Real.exp (β * a)) *
        ((n + 1 : ℝ) * (16 * Real.exp (β * b * r + (β * b) ^ 2 * T / 2))) := by
  let ν := finiteBridgeMeasure volume euclideanHeatTransition (n + 1) g x y
  let F (z : Space4) := ENNReal.ofReal (Real.exp (β * b * ‖z‖))
  let C := ((n + 1).factorial : ℝ) / β ^ (n + 1) * Real.exp (β * a)
  let E := 16 * Real.exp (β * b * r + (β * b) ^ 2 * T / 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hF : Measurable F := (measurable_const.mul measurable_id.norm).exp.ennreal_ofReal
  have hFF (z : Space4) : F z < ∞ := ENNReal.ofReal_lt_top
  have hMoment : (∫⁻ z, bridgeSlotTotal F (n + 1) z ∂ν) ≤ (↑(n + 1) : ℝ≥0∞) * ENNReal.ofReal E :=
    euclidean_bridgeSlotTotal_exp_norm_moment (mul_nonneg hβ.le hb) hT (n + 1) g hg hTotal x y hx hy
  have hFin : (↑(n + 1) : ℝ≥0∞) * ENNReal.ofReal E < ∞ :=
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top
  have hInt : Integrable (fun z => (bridgeSlotTotal F (n + 1) z).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top (bridgeSlotTotal_measurable hF _).aemeasurable (hMoment.trans_lt hFin).ne
  have hP (z : BridgeCoordinates Space4 (n + 1)) :
      ‖bridgePotentialProduct U (n + 1) z‖ ≤ C * (bridgeSlotTotal F (n + 1) z).toReal := by
    let m := bridgeSlotRadius (n + 1) z
    have hMax := ENNReal.toReal_mono (bridgeSlotTotal_finite F hFF _ z).ne
      (bridgeSlotTotal_radius (fun v => ENNReal.ofReal (Real.exp (β * b * v))) n z)
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hMax
    calc
      _ ≤ (a + b * m) ^ (n + 1) := bridgePotentialProduct_linear_bound U ha hb hU (n + 1) z
      _ ≤ (((n + 1).factorial : ℝ) / β ^ (n + 1)) * Real.exp (β * (a + b * m)) :=
        power_le_exp_factorial hβ (add_nonneg ha (mul_nonneg hb (bridgeSlotRadius_nonneg _ _))) (n + 1)
      _ = C * Real.exp (β * b * m) := by rw [mul_add, Real.exp_add, mul_assoc, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hMax hC
  refine ⟨fun hUm => (hInt.const_mul C).mono' (bridgePotentialProduct_measurable U hUm _).aestronglyMeasurable
    (Eventually.of_forall hP), ?_⟩
  rw [bridgePotentialValue_eq_expectation volume euclideanHeatTransition euclideanHeatTransition_measurable
    (fun _ => euclideanHeatTransition_lt_top _) euclideanHeatTransition_pos U _ g hg x y]
  calc
    _ ≤ ∫ z, ‖bridgePotentialProduct U (n + 1) z‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ z, C * (bridgeSlotTotal F (n + 1) z).toReal ∂ν :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hInt.const_mul C) (Eventually.of_forall hP)
    _ = C * (∫⁻ z, bridgeSlotTotal F (n + 1) z ∂ν).toReal := by
      rw [integral_const_mul, integral_toReal (bridgeSlotTotal_measurable hF _).aemeasurable
        (Eventually.of_forall (bridgeSlotTotal_finite F hFF _))]
    _ ≤ _ := by
      have h := ENNReal.toReal_mono hFin.ne hMoment
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hE, Nat.cast_add, Nat.cast_one] at h
      exact mul_le_mul_of_nonneg_left h hC

/-- A geometric majorant for the actual Euclidean Dyson coefficients for a
potential of at most linear spatial growth. -/
theorem euclidean_bridgeDysonTerm_linear_bound (U : Space4 → ℂ) {a b β r T : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 < β) (hT : 0 < T) (hU : ∀ z, ‖U z‖ ≤ a + b * ‖z‖)
    (n : ℕ) (x y : Space4) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖bridgeDysonTerm volume euclideanHeatTransition U (n + 1) T x y‖ ≤
      (euclideanHeat4 T (x - y) * (Real.exp (β * a) * (16 * Real.exp (β * b * r + (β * b) ^ 2 * T / 2)))) *
        ((n + 1 : ℝ) * (T / β) ^ (n + 1)) := by
  let m := n + 1
  let ν := (bridgeReference (volume : Measure ℝ) m).restrict (bridgeTimeSimplex m T)
  have hVol : ν univ = ENNReal.ofReal (T ^ m / (m.factorial : ℝ)) := by
    dsimp [ν]
    rw [Measure.restrict_apply_univ, bridgeTimeSimplex_volume m hT.le]
  letI : IsFiniteMeasure ν := ⟨hVol.trans_lt ENNReal.ofReal_lt_top⟩
  have hB : ∀ᵐ q ∂ν, ‖bridgePotentialValue volume euclideanHeatTransition U m (orderedBridgeGaps m T q) x y‖ ≤
      (((m.factorial : ℝ) / β ^ m) * Real.exp (β * a)) *
        ((n + 1 : ℝ) * (16 * Real.exp (β * b * r + (β * b) ^ 2 * T / 2))) := by
    filter_upwards [ae_restrict_mem (μ := bridgeReference volume m) (bridgeTimeSimplex_measurable m T)] with q hq
    exact (euclidean_bridgePotentialValue_linear_bound U ha hb hβ hT hU n _ (orderedBridgeGaps_pos m hT hq)
      (orderedBridgeGaps_sum m T q) x y hx hy).2
  have hNorm := norm_integral_le_of_norm_le_const (μ := ν) hB
  rw [measureReal_def, hVol, ENNReal.toReal_ofReal (by positivity)] at hNorm
  unfold bridgeDysonTerm
  rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, euclideanHeatTransition,
    ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _)]
  refine (mul_le_mul_of_nonneg_left hNorm (euclideanHeat4_nonneg _ _)).trans_eq ?_
  rw [div_pow]
  field_simp [hβ.ne', (by positivity : (m.factorial : ℝ) ≠ 0)]
  ring

theorem euclidean_bridgeDysonTerm_linear_norm_summable (U : Space4 → ℂ) {a b T : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 < T) (hU : ∀ z, ‖U z‖ ≤ a + b * ‖z‖) (x y : Space4) :
    Summable (fun n => ‖bridgeDysonTerm volume euclideanHeatTransition U n T x y‖) := by
  let r := max ‖x‖ ‖y‖
  let β := 2 * T
  have hβ : 0 < β := by dsimp [β]; positivity
  have hRatio : ‖T / β‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg hT.le hβ.le)]
    exact (div_lt_one hβ).2 (by dsimp [β]; linarith)
  let C := euclideanHeat4 T (x - y) * (Real.exp (β * a) * (16 * Real.exp (β * b * r + (β * b) ^ 2 * T / 2)))
  have hGeom : Summable (fun n : ℕ => C * ((n : ℝ) * (T / β) ^ n)) := by
    simpa only [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1 hRatio).mul_left C
  apply (summable_nat_add_iff 1).mp
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => by simpa only [Nat.cast_add, Nat.cast_one] using
      euclidean_bridgeDysonTerm_linear_bound U ha hb hβ hT hU n x y (le_max_left _ _) (le_max_right _ _))
    ((summable_nat_add_iff 1).mpr hGeom)

private theorem bridgePotentialProduct_eq_of_radius_lt (U V : Space4 → ℂ) {S : ℝ}
    (hAgree : ∀ z, ‖z‖ < S → U z = V z) (n : ℕ) (z : BridgeCoordinates Space4 n)
    (hz : bridgeSlotRadius n z < S) : bridgePotentialProduct U n z = bridgePotentialProduct V n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bridgePotentialProduct, bridgePotentialProduct,
      hAgree z.1 ((le_max_left _ _).trans_lt hz), ih z.2 ((le_max_right _ _).trans_lt hz)]

private theorem euclidean_bridgePotentialValue_linear_sub_bound (U V : Space4 → ℂ)
    (hUm : Measurable U) (hVm : Measurable V) {a b β r R T : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 < β) (hR : 0 ≤ R) (hT : 0 < T)
    (hU : ∀ z, ‖U z‖ ≤ a + b * ‖z‖) (hV : ∀ z, ‖V z‖ ≤ a + b * ‖z‖)
    (hAgree : ∀ z, ‖z‖ < r + R → U z = V z)
    (n : ℕ) (g : Fin (n + 2) → ℝ) (hg : ∀ j, 0 < g j) (hTotal : (∑ j, g j) = T)
    (x y : Space4) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖bridgePotentialValue volume euclideanHeatTransition U (n + 1) g x y -
      bridgePotentialValue volume euclideanHeatTransition V (n + 1) g x y‖ ≤
      (2 * ((((n + 1).factorial : ℝ) / β ^ (n + 1)) * Real.exp (β * a))) *
        ((n + 1 : ℝ) * (16 * Real.exp (β * b * r + (β * b) ^ 2 * T / 2 - R ^ 2 / (4 * T)))) := by
  let ν := finiteBridgeMeasure volume euclideanHeatTransition (n + 1) g x y
  let B : Set Space4 := {z | r + R ≤ ‖z‖}
  let F : Space4 → ℝ≥0∞ := B.indicator (fun z => ENNReal.ofReal (Real.exp (β * b * ‖z‖)))
  let C := 2 * ((((n + 1).factorial : ℝ) / β ^ (n + 1)) * Real.exp (β * a))
  let E := 16 * Real.exp (β * b * r + (β * b) ^ 2 * T / 2 - R ^ 2 / (4 * T))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hF : Measurable F := (measurable_const.mul measurable_id.norm).exp.ennreal_ofReal.indicator
    (measurableSet_le measurable_const measurable_id.norm)
  have hFF (z : Space4) : F z < ∞ := by by_cases hz : z ∈ B <;> simp [F, hz]
  have hMoment : (∫⁻ z, bridgeSlotTotal F (n + 1) z ∂ν) ≤ (↑(n + 1) : ℝ≥0∞) * ENNReal.ofReal E :=
    euclidean_bridgeSlotTotal_exp_norm_outside_cube (mul_nonneg hβ.le hb) hR hT (n + 1) g hg hTotal x y hx hy
  have hFin : (↑(n + 1) : ℝ≥0∞) * ENNReal.ofReal E < ∞ :=
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top
  have hInt : Integrable (fun z => (bridgeSlotTotal F (n + 1) z).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top (bridgeSlotTotal_measurable hF _).aemeasurable (hMoment.trans_lt hFin).ne
  have hP (z : BridgeCoordinates Space4 (n + 1)) :
      ‖bridgePotentialProduct U (n + 1) z - bridgePotentialProduct V (n + 1) z‖ ≤
        C * (bridgeSlotTotal F (n + 1) z).toReal := by
    let m := bridgeSlotRadius (n + 1) z
    by_cases hz : m < r + R
    · rw [bridgePotentialProduct_eq_of_radius_lt U V hAgree (n + 1) z hz, sub_self, norm_zero]
      exact mul_nonneg hC ENNReal.toReal_nonneg
    · have hMax := bridgeSlotTotal_radius ({v : ℝ | r + R ≤ v}.indicator
        (fun v => ENNReal.ofReal (Real.exp (β * b * v)))) n z
      have hMax' : ENNReal.ofReal (Real.exp (β * b * m)) ≤ bridgeSlotTotal F (n + 1) z := by
        have hRmem : m ∈ {v : ℝ | r + R ≤ v} := le_of_not_gt hz
        rw [show bridgeSlotRadius (n + 1) z = m from rfl, indicator_of_mem hRmem] at hMax
        exact hMax
      have hReal := ENNReal.toReal_mono (bridgeSlotTotal_finite F hFF _ z).ne hMax'
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hReal
      calc
        _ ≤ ‖bridgePotentialProduct U (n + 1) z‖ + ‖bridgePotentialProduct V (n + 1) z‖ := norm_sub_le _ _
        _ ≤ 2 * (a + b * m) ^ (n + 1) := by
          rw [two_mul]
          exact add_le_add (bridgePotentialProduct_linear_bound U ha hb hU (n + 1) z)
            (bridgePotentialProduct_linear_bound V ha hb hV (n + 1) z)
        _ ≤ 2 * ((((n + 1).factorial : ℝ) / β ^ (n + 1)) * Real.exp (β * (a + b * m))) :=
          mul_le_mul_of_nonneg_left (power_le_exp_factorial hβ
            (add_nonneg ha (mul_nonneg hb (bridgeSlotRadius_nonneg _ _))) _) (by norm_num)
        _ = C * Real.exp (β * b * m) := by dsimp [C]; rw [mul_add, Real.exp_add]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_left hReal hC
  have hUI := (euclidean_bridgePotentialValue_linear_bound U ha hb hβ hT hU n g hg hTotal x y hx hy).1 hUm
  have hVI := (euclidean_bridgePotentialValue_linear_bound V ha hb hβ hT hV n g hg hTotal x y hx hy).1 hVm
  simp_rw [bridgePotentialValue_eq_expectation volume euclideanHeatTransition euclideanHeatTransition_measurable
    (fun _ => euclideanHeatTransition_lt_top _) euclideanHeatTransition_pos _ _ g hg x y]
  rw [← integral_sub hUI hVI]
  calc
    _ ≤ ∫ z, ‖bridgePotentialProduct U (n + 1) z - bridgePotentialProduct V (n + 1) z‖ ∂ν :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, C * (bridgeSlotTotal F (n + 1) z).toReal ∂ν :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hInt.const_mul C) (Eventually.of_forall hP)
    _ = C * (∫⁻ z, bridgeSlotTotal F (n + 1) z ∂ν).toReal := by
      rw [integral_const_mul, integral_toReal (bridgeSlotTotal_measurable hF _).aemeasurable
        (Eventually.of_forall (bridgeSlotTotal_finite F hFF _))]
    _ ≤ _ := by
      have h := ENNReal.toReal_mono hFin.ne hMoment
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hE, Nat.cast_add, Nat.cast_one] at h
      exact mul_le_mul_of_nonneg_left h hC

private theorem euclidean_bridgeDysonTerm_linear_sub_bound (U V : Space4 → ℂ)
    (hUm : Measurable U) (hVm : Measurable V) {a b β r R T : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 < β) (hR : 0 ≤ R) (hT : 0 < T)
    (hU : ∀ z, ‖U z‖ ≤ a + b * ‖z‖) (hV : ∀ z, ‖V z‖ ≤ a + b * ‖z‖)
    (hAgree : ∀ z, ‖z‖ < r + R → U z = V z)
    (n : ℕ) (x y : Space4) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖bridgeDysonTerm volume euclideanHeatTransition U (n + 1) T x y -
      bridgeDysonTerm volume euclideanHeatTransition V (n + 1) T x y‖ ≤
      (euclideanHeat4 T (x - y) * (2 * Real.exp (β * a) *
        (16 * Real.exp (β * b * r + (β * b) ^ 2 * T / 2 - R ^ 2 / (4 * T))))) *
        ((n + 1 : ℝ) * (T / β) ^ (n + 1)) := by
  let m := n + 1
  let ν := (bridgeReference (volume : Measure ℝ) m).restrict (bridgeTimeSimplex m T)
  let f (W : Space4 → ℂ) q := bridgePotentialValue volume euclideanHeatTransition W m (orderedBridgeGaps m T q) x y
  have hVol : ν univ = ENNReal.ofReal (T ^ m / (m.factorial : ℝ)) := by
    dsimp [ν]
    rw [Measure.restrict_apply_univ, bridgeTimeSimplex_volume m hT.le]
  letI : IsFiniteMeasure ν := ⟨hVol.trans_lt ENNReal.ofReal_lt_top⟩
  have hOn : ∀ᵐ q ∂ν, q ∈ bridgeTimeSimplex m T := ae_restrict_mem (bridgeTimeSimplex_measurable m T)
  have hI (W : Space4 → ℂ) (hWm : Measurable W) (hW : ∀ z, ‖W z‖ ≤ a + b * ‖z‖) : Integrable (f W) ν := by
    let C₀ := (((m.factorial : ℝ) / β ^ m) * Real.exp (β * a)) *
      ((n + 1 : ℝ) * (16 * Real.exp (β * b * r + (β * b) ^ 2 * T / 2)))
    apply (integrable_const C₀).mono' (bridgePotentialValue_ordered_measurable volume euclideanHeatTransition
      euclideanHeatTransition_joint_measurable W hWm m T x y).aestronglyMeasurable
    filter_upwards [hOn] with q hq
    exact (euclidean_bridgePotentialValue_linear_bound W ha hb hβ hT hW n _ (orderedBridgeGaps_pos m hT hq)
      (orderedBridgeGaps_sum m T q) x y hx hy).2
  have hB : ∀ᵐ q ∂ν, ‖f U q - f V q‖ ≤
      (2 * (((m.factorial : ℝ) / β ^ m) * Real.exp (β * a))) *
        ((n + 1 : ℝ) * (16 * Real.exp (β * b * r + (β * b) ^ 2 * T / 2 - R ^ 2 / (4 * T)))) := by
    filter_upwards [hOn] with q hq
    exact euclidean_bridgePotentialValue_linear_sub_bound U V hUm hVm ha hb hβ hR hT hU hV hAgree n _
      (orderedBridgeGaps_pos m hT hq) (orderedBridgeGaps_sum m T q) x y hx hy
  have hNorm := norm_integral_le_of_norm_le_const (μ := ν) hB
  rw [measureReal_def, hVol, ENNReal.toReal_ofReal (by positivity)] at hNorm
  change ‖(euclideanHeatTransition T x y).toReal • (∫ q, f U q ∂ν) -
    (euclideanHeatTransition T x y).toReal • (∫ q, f V q ∂ν)‖ ≤ _
  rw [← smul_sub, ← integral_sub (hI U hUm hU) (hI V hVm hV), norm_smul,
    Real.norm_of_nonneg ENNReal.toReal_nonneg, euclideanHeatTransition,
    ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _)]
  refine (mul_le_mul_of_nonneg_left hNorm (euclideanHeat4_nonneg _ _)).trans_eq ?_
  rw [div_pow]
  field_simp [hβ.ne', (by positivity : (m.factorial : ℝ) ≠ 0)]
  ring

/-- Euclidean kernel comparison for linearly growing potentials that agree
inside a larger box. This estimate includes bounded truncations, uniformly
in the truncation level as long as they preserve the agreement box. -/
theorem euclidean_bridgeDysonKernel_linear_box_sub_bound (U V : Space4 → ℂ)
    (hUm : Measurable U) (hVm : Measurable V) {a b r R T : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 ≤ R) (hT : 0 < T)
    (hU : ∀ z, ‖U z‖ ≤ a + b * ‖z‖) (hV : ∀ z, ‖V z‖ ≤ a + b * ‖z‖)
    (hAgree : ∀ z, ‖z‖ < r + R → U z = V z) (x y : Space4) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖bridgeDysonKernel volume euclideanHeatTransition U T x y -
      bridgeDysonKernel volume euclideanHeatTransition V T x y‖ ≤
      64 * euclideanHeat4 T (x - y) * Real.exp (2 * T * a + 2 * T * b * r + 2 * b ^ 2 * T ^ 3 - R ^ 2 / (4 * T)) := by
  let β := 2 * T
  have hβ : 0 < β := by dsimp [β]; positivity
  have hRatio : T / β = 1 / 2 := by dsimp [β]; field_simp [hT.ne']; ring
  let f (W : Space4 → ℂ) (n : ℕ) := bridgeDysonTerm volume euclideanHeatTransition W n T x y
  let C := euclideanHeat4 T (x - y) * (2 * Real.exp (β * a) *
    (16 * Real.exp (β * b * r + (β * b) ^ 2 * T / 2 - R ^ 2 / (4 * T))))
  have hU' := (euclidean_bridgeDysonTerm_linear_norm_summable U ha hb hT hU x y).of_norm
  have hV' := (euclidean_bridgeDysonTerm_linear_norm_summable V ha hb hT hV x y).of_norm
  have hS := hU'.sub hV'
  have hEndpoint : (euclideanHeatTransition T x y).toReal ≠ 0 :=
    (ENNReal.toReal_pos (euclideanHeatTransition_pos hT x y).ne' (euclideanHeatTransition_lt_top T x y).ne).ne'
  have hZero : f U 0 - f V 0 = 0 := by
    simp only [f, bridgeDysonTerm_zero volume euclideanHeatTransition U T x y hEndpoint,
      bridgeDysonTerm_zero volume euclideanHeatTransition V T x y hEndpoint, sub_self]
  change ‖(∑' n, f U n) - ∑' n, f V n‖ ≤ _
  rw [← hU'.tsum_sub hV', hS.tsum_eq_zero_add, hZero, zero_add]
  have hHalf : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hGeom := (hasSum_coe_mul_geometric_of_norm_lt_one hHalf).summable
  have hGeom' : Summable (fun n : ℕ => (n + 1 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hGeom
  have hGeomSum : (∑' n : ℕ, (n + 1 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) = 2 := by
    have h := hGeom.tsum_eq_zero_add
    rw [tsum_coe_mul_geometric_of_norm_lt_one hHalf] at h
    norm_num at h
    simpa using h.symm
  have hMaj (n : ℕ) : ‖f U (n + 1) - f V (n + 1)‖ ≤ C * ((n + 1 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) := by
    simpa only [hRatio] using euclidean_bridgeDysonTerm_linear_sub_bound U V hUm hVm ha hb hβ hR hT
      hU hV hAgree n x y hx hy
  have hNorm := Summable.of_nonneg_of_le (fun n => norm_nonneg (f U (n + 1) - f V (n + 1))) hMaj (hGeom'.mul_left C)
  calc
    _ ≤ ∑' n, ‖f U (n + 1) - f V (n + 1)‖ := norm_tsum_le_tsum_norm hNorm
    _ ≤ ∑' n : ℕ, C * ((n + 1 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) := hNorm.tsum_le_tsum hMaj (hGeom'.mul_left C)
    _ = _ := by
      rw [hGeom'.tsum_mul_left, hGeomSum]
      dsimp [C, β]
      have he : (2 * T * b) ^ 2 * T / 2 = 2 * b ^ 2 * T ^ 3 := by ring
      calc
        _ = 64 * euclideanHeat4 T (x - y) * (Real.exp (2 * T * a) *
            Real.exp (2 * T * b * r + (2 * T * b) ^ 2 * T / 2 - R ^ 2 / (4 * T))) := by ring
        _ = _ := by
          rw [← Real.exp_add, he]
          congr 2
          ring

/-- Compare a bounded periodic potential to a genuinely linearly growing
Euclidean potential. The two errors are the nonzero winding mass and the
weighted exit of an intermediate Euclidean bridge observation. -/
theorem bridgeDysonKernel_linear_winding_box_error {L : ℝ} [Fact (0 < L)]
    (U : PAMTorus L → ℂ) (V : Space4 → ℂ) (hUm : Measurable U) (hVm : Measurable V) {a b r R T : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 ≤ R) (hT : 0 < T)
    (hU : ∀ z, ‖U z‖ ≤ a) (hV : ∀ z, ‖V z‖ ≤ a + b * ‖z‖)
    (hAgree : ∀ z, ‖z‖ < r + R → U (torusProjection4 L z) = V z)
    (x y : Space4) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖bridgeDysonKernel (periodMeasure4 L) (periodicHeatTransition L) (U ∘ torusProjection4 L) T x y -
      bridgeDysonKernel volume euclideanHeatTransition V T x y‖ ≤
      (periodHeat4Real L T (x - y) - euclideanHeat4 T (x - y)) * Real.exp (a * T) +
      64 * euclideanHeat4 T (x - y) * Real.exp (2 * T * a + 2 * T * b * r + 2 * b ^ 2 * T ^ 3 - R ^ 2 / (4 * T)) := by
  let A := bridgeDysonKernel (periodMeasure4 L) (periodicHeatTransition L) (U ∘ torusProjection4 L) T x y
  let B := bridgeDysonKernel volume euclideanHeatTransition (U ∘ torusProjection4 L) T x y
  let C := bridgeDysonKernel volume euclideanHeatTransition V T x y
  have hU' (z : Space4) : ‖(U ∘ torusProjection4 L) z‖ ≤ a + b * ‖z‖ :=
    (hU _).trans (le_add_of_nonneg_right (mul_nonneg hb (norm_nonneg _)))
  calc
    _ ≤ ‖A - B‖ + ‖B - C‖ := by simpa only [dist_eq_norm] using dist_triangle A B C
    _ ≤ _ := add_le_add (bridgeDysonKernel_winding_error U hUm ha hU hT x y)
      (euclidean_bridgeDysonKernel_linear_box_sub_bound (U ∘ torusProjection4 L) V
        (hUm.comp (torusProjection4_measurePreserving L).measurable) hVm ha hb hR hT hU' hV hAgree x y hx hy)

theorem euclidean_bridgeDysonKernel_clipping_error (V : Space4 → ℝ) (hVm : Measurable V) {a b M r R T : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ M) (hR : 0 ≤ R) (hT : 0 < T)
    (hV : ∀ z, |V z| ≤ a + b * ‖z‖) (hCap : a + b * (r + R) ≤ M)
    (x y : Space4) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖bridgeDysonKernel volume euclideanHeatTransition (fun z => (V z : ℂ)) T x y -
      bridgeDysonKernel volume euclideanHeatTransition (bridgeClippedPotential M V) T x y‖ ≤
      64 * euclideanHeat4 T (x - y) * Real.exp (2 * T * a + 2 * T * b * r + 2 * b ^ 2 * T ^ 3 - R ^ 2 / (4 * T)) := by
  have hCm : Measurable (bridgeClippedPotential M V) :=
    Complex.continuous_ofReal.measurable.comp (measurable_const.max (measurable_const.min hVm))
  have hC (z : Space4) : ‖bridgeClippedPotential M V z‖ ≤ a + b * ‖z‖ := by
    rw [bridgeClippedPotential, Complex.norm_real, Real.norm_eq_abs]
    refine (abs_le.mpr ⟨le_max_of_le_right (le_min ?_ (neg_abs_le (V z))),
      max_le ((neg_nonpos.mpr hM).trans (abs_nonneg _)) ((min_le_right _ _).trans (le_abs_self _))⟩).trans (hV z)
    exact (neg_nonpos.mpr (abs_nonneg _)).trans hM
  have hEq (z : Space4) (hz : ‖z‖ < r + R) : (V z : ℂ) = bridgeClippedPotential M V z := by
    have hSmall : |V z| ≤ M := (hV z).trans ((add_le_add_left (mul_le_mul_of_nonneg_left hz.le hb) a).trans hCap)
    rw [bridgeClippedPotential, min_eq_right (abs_le.mp hSmall).2, max_eq_right (abs_le.mp hSmall).1]
  exact euclidean_bridgeDysonKernel_linear_box_sub_bound _ _ (Complex.continuous_ofReal.measurable.comp hVm) hCm
    ha hb hR hT (fun z => by simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hV z)
    hC hEq x y hx hy

end PAM4D
