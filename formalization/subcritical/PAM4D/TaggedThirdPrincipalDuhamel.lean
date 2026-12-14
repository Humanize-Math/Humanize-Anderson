import PAM4D.TaggedThirdTransport
import PAM4D.TaggedUpwardSmoothing
import PAM4D.WilsonZeroMassProjection

/-!
# Moving-radius Duhamel for the singular leading attachments
-/

open Function MeasureTheory Set
open scoped Classical Interval ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "Z" => (Fin 5 → PAMTorus L)

theorem taggedFreeThirdRawDerivative4_isFiniteMeasure {s : ℝ} (hs : 0 < s) (q : Fin 3) (flip : Bool) :
    IsFiniteMeasure (taggedFreeThirdRawDerivative4 (L := L) s q flip) := by
  let K := taggedFreeThirdHeatDensity4 (L := L) s
  let μ : Measure (PAMTorus L) := volume.withDensity fun d => (K d : ℝ≥0∞)
  have hK : Measurable K := ((compactTorusHeat4_measurable L s).const_mul _).real_toNNReal
  have hI : Integrable (fun d => (K d : ℝ)) := by
    simp_rw [K,taggedFreeThirdHeatDensity4_coe hs.le]
    exact (uvCompactTorusHeat4_continuous hs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) |>.const_mul _
  letI : IsFiniteMeasure μ := ⟨by
    rw [show μ = volume.withDensity (fun d => (K d:ℝ≥0∞)) from rfl, withDensity_apply _ .univ,
      setLIntegral_univ]
    have h : ∀ d, (K d : ℝ≥0∞) = ‖(K d : ℝ)‖ₑ := fun d => by
      rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal]
    simp_rw [h]
    exact hasFiniteIntegral_iff_enorm.mp hI.hasFiniteIntegral⟩
  change IsFiniteMeasure (μ.map (fun d => taggedThirdRelativePlacement d q flip))
  infer_instance

set_option maxHeartbeats 850000 in
/-- The principal term has a moving-radius Duhamel formula on precisely
the physical anchored singular measure. Both terms from differentiating
the coefficient and the raw propagator are carried to the final radius. -/
theorem taggedFreeThirdPlacement4_moving_duhamel {ε δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ht : 0 < t)
    (q : Fin 3) (flip : Bool) (a da : ℝ → ℂ)
    (hD : ∀ v ∈ Icc 0 t, HasDerivAt a (da v) v) (z : Z) :
    let s (v : ℝ) := taggedHeatClock ε v
    let R (v : ℝ) := compactRelativeMeasureSmoothing4 L (δ*s v) (taggedFreeThirdRaw4 (s v) q flip) (fun _ => 1)
    let dR (v : ℝ) := compactRelativeMeasureSmoothing4 L (δ*s v) (taggedFreeThirdRawDerivative4 (s v) q flip) (fun _ => 1)
    let g (v : ℝ) := da v * compactRelativeMeasureSmoothing4 L (δ*s t) (taggedFreeThirdRaw4 (s v) q flip) (fun _ => 1) z +
      a v * compactRelativeMeasureSmoothing4 L (δ*s t) (taggedFreeThirdRawDerivative4 (s v) q flip) (fun _ => 1) z
    IntervalIntegrable g volume 0 t →
    a t * R t z =
      a 0 * compactRelativeSmoothing4 L (δ*(s t-s 0)) (R 0) z +
      ∫ v in Ioo 0 t, da v * compactRelativeSmoothing4 L (δ*(s t-s v)) (R v) z +
        a v * compactRelativeSmoothing4 L (δ*(s t-s v)) (dR v) z := by
  intro s R dR g hI
  let ψ (w : Z) : ℂ := compactDiagonalProfile4 L (δ*s t) (z-w)
  have hψ : Measurable ψ := (Complex.continuous_ofReal.measurable.comp
    (compactDiagonalProfile4_measurable L _)).comp (measurable_const.sub measurable_id)
  obtain ⟨B,hB⟩ := compactDiagonalProfile4_bounded (n := 5) L (mul_pos hδ (taggedHeatClock_pos hε t))
  have hψB (w : Z) : ‖ψ w‖ ≤ B := hB (z-w)
  let F (v : ℝ) := a v * ∫ w, ψ w ∂taggedFreeThirdRaw4 (s v) q flip
  have hF (v : ℝ) (hv : v ∈ Set.uIcc (0:ℝ) t) : HasDerivAt F (g v) v := by
    have hv' : v ∈ Icc (0:ℝ) t := by simpa only [uIcc_of_le ht.le] using hv
    have h := (hD v hv').mul (taggedFreeThirdRaw4_test_hasDerivAt hε v q flip ψ hψ hψB)
    simpa only [F,g,ψ,compactRelativeMeasureSmoothing4,mul_one] using h
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hI
  have hMono {v : ℝ} (hv : v < t) : 0 < δ*(s t-s v) := by
    apply mul_pos hδ (sub_pos.mpr _)
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hv (by norm_num))) (sq_pos_of_pos hε)
  have hR (v : ℝ) (hv : v < t) : compactRelativeSmoothing4 L (δ*(s t-s v)) (R v) z =
      compactRelativeMeasureSmoothing4 L (δ*s t) (taggedFreeThirdRaw4 (s v) q flip) (fun _ => 1) z := by
    let μ := taggedFreeThirdRaw4 (L := L) (s v) q flip
    letI : IsFiniteMeasure μ := taggedFreeThirdRaw4_isFiniteMeasure (L := L) (s v) q flip
    unfold R
    rw [compactRelativeMeasureSmoothing4_transport (hMono hv) (mul_pos hδ (taggedHeatClock_pos hε v)) μ (integrable_const (1:ℂ))]
    congr 1
    ring
  have hdR (v : ℝ) (hv : v < t) : compactRelativeSmoothing4 L (δ*(s t-s v)) (dR v) z =
      compactRelativeMeasureSmoothing4 L (δ*s t) (taggedFreeThirdRawDerivative4 (s v) q flip) (fun _ => 1) z := by
    let μ := taggedFreeThirdRawDerivative4 (L := L) (s v) q flip
    letI : IsFiniteMeasure μ := taggedFreeThirdRawDerivative4_isFiniteMeasure (taggedHeatClock_pos hε v) q flip
    unfold dR
    rw [compactRelativeMeasureSmoothing4_transport (hMono hv) (mul_pos hδ (taggedHeatClock_pos hε v)) μ (integrable_const (1:ℂ))]
    congr 1
    ring
  have hSrc : (∫ v in Ioo 0 t, da v * compactRelativeSmoothing4 L (δ*(s t-s v)) (R v) z +
      a v * compactRelativeSmoothing4 L (δ*(s t-s v)) (dR v) z) = ∫ v in (0:ℝ)..t, g v := by
    rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo (fun v hv => by rw [hR v hv.2,hdR v hv.2])
  rw [hSrc,hR 0 ht,hFTC]
  have hA₀ : a 0 * compactRelativeMeasureSmoothing4 L (δ * s t) (taggedFreeThirdRaw4 (s 0) q flip) (fun _ => 1) z = F 0 := by
    simp only [F,ψ,compactRelativeMeasureSmoothing4,mul_one]
  rw [hA₀, add_comm (F 0), sub_add_cancel]
  simp only [F,R,ψ,compactRelativeMeasureSmoothing4,mul_one]

set_option maxHeartbeats 850000 in
theorem taggedFreeThirdPlacement4_complete_duhamel {ε δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ht : 0 < t)
    (q : Fin 3) (flip : Bool) (a da : ℝ → ℂ) (hD : ∀ v ∈ Icc 0 t, HasDerivAt a (da v) v) :
    let s (v : ℝ) := taggedHeatClock ε v
    let R (v : ℝ) := compactRelativeMeasureSmoothing4 L (δ*s v) (taggedFreeThirdRaw4 (s v) q flip) (fun _ => 1)
    let dR (v : ℝ) := compactRelativeMeasureSmoothing4 L (δ*s v) (taggedFreeThirdRawDerivative4 (s v) q flip) (fun _ => 1)
    (∀ z : Z, IntervalIntegrable (fun v =>
      da v * compactRelativeMeasureSmoothing4 L (δ*s t) (taggedFreeThirdRaw4 (s v) q flip) (fun _ => 1) z +
        a v * compactRelativeMeasureSmoothing4 L (δ*s t) (taggedFreeThirdRawDerivative4 (s v) q flip) (fun _ => 1) z) volume 0 t) →
    ∀ x : Fin 6 → PAMTorus L, a t * wilsonRelativeLift (R t) x =
      a 0 * wilsonExteriorHeatTransport (δ*(s t-s 0)) (wilsonRelativeLift (R 0)) x +
      ∫ v in Ioo 0 t,
        da v * wilsonExteriorHeatTransport (δ*(s t-s v)) (wilsonRelativeLift (R v)) x +
          a v * wilsonExteriorHeatTransport (δ*(s t-s v)) (wilsonRelativeLift (dR v)) x := by
  intro s R dR hI x
  let z : Z := fun j => x j.succ-x 0
  have h := taggedFreeThirdPlacement4_moving_duhamel (L := L) hε hδ ht q flip a da hD z (hI z)
  have hPos (v : ℝ) (hv : v < t) : 0 < δ*(s t-s v) := by
    exact mul_pos hδ (sub_pos.mpr (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hv (by norm_num))) (sq_pos_of_pos hε)))
  have hP (v : ℝ) (hv : v < t) : wilsonExteriorHeatTransport (δ*(s t-s v)) (wilsonRelativeLift (R v)) x =
      compactRelativeSmoothing4 L (δ*(s t-s v)) (R v) z := by
    let μ := taggedFreeThirdRaw4 (L := L) (s v) q flip
    letI : IsFiniteMeasure μ := taggedFreeThirdRaw4_isFiniteMeasure (L := L) (s v) q flip
    have hM : Measurable (R v) := compactRelativeMeasureSmoothing4_measurable _ μ measurable_const
    obtain ⟨B,hB⟩ := compactRelativeMeasureSmoothing4_bounded (mul_pos hδ (taggedHeatClock_pos hε v)) μ (integrable_const (1:ℂ))
    exact congrFun (wilsonExteriorHeatTransport_relativeLift (hPos v hv) hM hB) x
  have hdP (v : ℝ) (hv : v < t) : wilsonExteriorHeatTransport (δ*(s t-s v)) (wilsonRelativeLift (dR v)) x =
      compactRelativeSmoothing4 L (δ*(s t-s v)) (dR v) z := by
    let μ := taggedFreeThirdRawDerivative4 (L := L) (s v) q flip
    letI : IsFiniteMeasure μ := taggedFreeThirdRawDerivative4_isFiniteMeasure (taggedHeatClock_pos hε v) q flip
    have hM : Measurable (dR v) := compactRelativeMeasureSmoothing4_measurable _ μ measurable_const
    obtain ⟨B,hB⟩ := compactRelativeMeasureSmoothing4_bounded (mul_pos hδ (taggedHeatClock_pos hε v)) μ (integrable_const (1:ℂ))
    exact congrFun (wilsonExteriorHeatTransport_relativeLift (hPos v hv) hM hB) x
  rw [hP 0 ht]
  refine h.trans ?_
  apply congrArg (fun y : ℂ => a 0 * compactRelativeSmoothing4 L (δ*(s t-s 0)) (R 0) z+y)
  exact setIntegral_congr_fun measurableSet_Ioo (fun v hv => by rw [hP v hv.2,hdP v hv.2])

end PAM4D
