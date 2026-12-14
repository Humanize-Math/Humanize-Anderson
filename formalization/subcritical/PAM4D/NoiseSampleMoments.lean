import PAM4D.NoiseChaining
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Measurability and moments of the continuous sample norm

Evaluation on a countable dense set determines the supremum distance.
The chaining tail gives every polynomial moment required for the
expectation of finite products of vertex coefficients.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContinuousMap ENNReal Interval

noncomputable section

namespace PAM4D

section ContinuousPath

variable {T Ω : Type*} [TopologicalSpace T] [CompactSpace T] [SeparableSpace T] [Nonempty T]
  [MeasurableSpace Ω]

theorem continuousSample_norm_measurable (A : Ω → C(T, ℂ))
    (hA : ∀ x, Measurable (fun ω ↦ A ω x)) : Measurable (fun ω ↦ ‖A ω‖) := by
  obtain ⟨d, hd⟩ := exists_dense_seq T
  have hEq (ω : Ω) : ‖A ω‖ = ⨆ n, ‖A ω (d n)‖ := by
    have hbd : BddAbove (range fun n ↦ ‖A ω (d n)‖) := ⟨‖A ω‖, by
      rintro _ ⟨n, rfl⟩
      exact (A ω).norm_coe_le_norm _⟩
    have hle (n : ℕ) : ‖A ω (d n)‖ ≤ ⨆ j, ‖A ω (d j)‖ := le_ciSup hbd n
    have hAll (x : T) : ‖A ω x‖ ≤ ⨆ j, ‖A ω (d j)‖ := by
      have hclosed : IsClosed {y : T | ‖A ω y‖ ≤ ⨆ j, ‖A ω (d j)‖} :=
        isClosed_le (A ω).continuous.norm continuous_const
      have hsub : range d ⊆ {y : T | ‖A ω y‖ ≤ ⨆ j, ‖A ω (d j)‖} := by
        rintro _ ⟨n, rfl⟩
        exact hle n
      exact closure_minimal hsub hclosed (hd x)
    exact le_antisymm ((ContinuousMap.norm_le _ ((norm_nonneg _).trans (hle 0))).mpr hAll)
      (ciSup_le fun n ↦ (A ω).norm_coe_le_norm _)
  simp_rw [hEq]
  exact Measurable.iSup fun n ↦ (hA (d n)).norm

/-- Pointwise measurable continuous samples are strongly measurable as
random elements of the compact sup norm space. -/
theorem continuousSample_stronglyMeasurable [SecondCountableTopology T] [LocallyCompactSpace T]
    (A : Ω → C(T, ℂ)) (hA : ∀ x, Measurable (fun ω ↦ A ω x)) : StronglyMeasurable A := by
  letI : MeasurableSpace C(T, ℂ) := borel _
  letI : BorelSpace C(T, ℂ) := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro S hS
  let U := {z : C(T, ℂ) × ℝ | Metric.ball z.1 z.2 ⊆ S}
  have hU : S = ⋃ z ∈ U, Metric.ball z.1 z.2 := by
    ext f
    simp only [mem_iUnion]
    constructor
    · intro hf
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hS f hf
      exact ⟨(f,r), hsub, Metric.mem_ball_self hr⟩
    · rintro ⟨z,hz,hf⟩
      exact hz hf
  obtain ⟨U', hUU', hcount, hUnion⟩ := isOpen_biUnion_countable U
    (fun z : C(T, ℂ) × ℝ ↦ Metric.ball z.1 z.2) (fun _ _ ↦ Metric.isOpen_ball)
  rw [hU, ← hUnion, preimage_iUnion₂]
  refine MeasurableSet.biUnion hcount fun z _ ↦ ?_
  have hM := continuousSample_norm_measurable (fun ω ↦ A ω - z.1)
    (fun x ↦ (hA x).sub measurable_const)
  simpa only [Metric.ball, preimage_setOf_eq, dist_eq_norm] using measurableSet_lt hM measurable_const

omit [SeparableSpace T] [Nonempty T] in
theorem continuousSample_joint_measurable [SecondCountableTopology T] [LocallyCompactSpace T]
    [MeasurableSpace T] [BorelSpace T] {A : Ω → C(T, ℂ)} (hA : StronglyMeasurable A) :
    Measurable (fun p : Ω × T ↦ A p.1 p.2) := by
  letI : MeasurableSpace C(T, ℂ) := borel _
  letI : BorelSpace C(T, ℂ) := ⟨rfl⟩
  have hEval : Continuous (fun p : C(T, ℂ) × T ↦ p.1 p.2) := continuous_eval
  exact hEval.measurable.comp ((hA.measurable.comp measurable_fst).prodMk measurable_snd)

omit [CompactSpace T] in
/-- Pointwise almost-sure equality of continuous versions can be imposed
simultaneously on the whole compact spatial sample. -/
theorem continuousSample_ae_eq {P : Measure Ω} {A B : Ω → C(T, ℂ)}
    (h : ∀ x, (fun ω ↦ A ω x) =ᵐ[P] fun ω ↦ B ω x) : A =ᵐ[P] B := by
  obtain ⟨d,hd⟩ := exists_dense_seq T
  filter_upwards [ae_all_iff.mpr (fun n ↦ h (d n))] with ω hω
  exact ContinuousMap.ext (congrFun (hd.equalizer (A ω).continuous (B ω).continuous (funext hω)))

end ContinuousPath

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 550000 in
/-- A sub-Gaussian tail beyond one positive scale gives all nonnegative
integer moments. The estimates do not require a density for the variable. -/
theorem integrable_pow_of_gaussian_tail {X : Ω → ℝ} (hX : Measurable X) (hX₀ : ∀ ω, 0 ≤ X ω)
    {K C : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    (hTail : ∀ r ≥ K, P {ω | r < X ω} ≤ ENNReal.ofReal (C * Real.exp (-(r / K) ^ 2)))
    (n : ℕ) : Integrable (fun ω ↦ X ω ^ n) P := by
  cases n with
  | zero => simp [integrable_const]
  | succ n =>
    let g (t : ℝ) := (n + 1 : ℝ) * t ^ n
    let D := C + Real.exp 1
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hg : Continuous g := continuous_const.mul (continuous_id.pow n)
    have hgn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ g t := by dsimp [g]; positivity
    have hgI (t : ℝ) : (∫ v in (0 : ℝ)..t, g v) = t ^ (n + 1) := by
      simp only [g, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
      field_simp
    have hTail' (t : ℝ) (ht : 0 < t) : P {ω | t < X ω} ≤ ENNReal.ofReal (D * Real.exp (-(t / K))) := by
      by_cases h : K ≤ t
      · refine (hTail t h).trans (ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ (Real.exp_nonneg _) hD))
        · exact le_add_of_nonneg_right (Real.exp_nonneg _)
        · apply Real.exp_le_exp.mpr
          have hratio : 1 ≤ t / K := (le_div_iff₀ hK).mpr (by simpa using h)
          nlinarith only [mul_nonneg (sub_nonneg.mpr hratio) (show 0 ≤ t / K by positivity)]
      · calc
          _ ≤ 1 := by rw [← measure_univ (μ := P)]; exact measure_mono (subset_univ _)
          _ = ENNReal.ofReal (Real.exp (1 - t / K) * Real.exp (-(1 - t / K))) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
          _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            have htK : t / K ≤ 1 := (div_le_iff₀ hK).mpr (by simpa using le_of_lt (lt_of_not_ge h))
            have hex : 1 ≤ Real.exp (1 - t / K) := Real.one_le_exp_iff.mpr (sub_nonneg.mpr htK)
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            refine hex.trans ?_
            rw [sub_eq_add_neg, Real.exp_add]
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (Real.exp_nonneg _)
    have hExp : IntegrableOn (fun t : ℝ ↦ D * Real.exp (-(t / K)) * g t) (Ioi 0) := by
      have hI := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ))
        (b := K⁻¹) (by linarith [Nat.cast_nonneg (α := ℝ) n]) le_rfl (inv_pos.mpr hK)
      have heq (t : ℝ) : (D * (n + 1 : ℝ)) * (t ^ (n : ℝ) * Real.exp (-K⁻¹ * t ^ (1 : ℝ))) =
          D * Real.exp (-(t / K)) * g t := by
        rw [Real.rpow_natCast, Real.rpow_one, show -K⁻¹ * t = -(t / K) by rw [div_eq_mul_inv]; ring]
        dsimp only [g]
        ring
      simpa only [heq] using hI.const_mul (D * (n + 1 : ℝ))
    refine ⟨(hX.pow_const _).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    have hEnorm (ω : Ω) : ‖X ω ^ (n + 1)‖ₑ = ENNReal.ofReal (∫ t in (0 : ℝ)..X ω, g t) := by
      rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (pow_nonneg (hX₀ ω) _), hgI]
    simp_rw [hEnorm]
    rw [lintegral_comp_eq_lintegral_meas_lt_mul P (.of_forall hX₀) hX.aemeasurable
      (fun t _ ↦ hg.intervalIntegrable 0 t) ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht ↦ hgn t ht.le))]
    refine (setLIntegral_mono' measurableSet_Ioi (g := fun t ↦ ENNReal.ofReal (D * Real.exp (-(t / K)) * g t)) ?_).trans_lt ?_
    · intro t ht
      change P {ω | t < X ω} * ENNReal.ofReal (g t) ≤ ENNReal.ofReal (D * Real.exp (-(t / K)) * g t)
      rw [ENNReal.ofReal_mul (mul_nonneg hD (Real.exp_nonneg (-(t / K))))]
      exact mul_le_mul_right' (hTail' t ht) _
    · have h := hasFiniteIntegral_iff_enorm.mp hExp.hasFiniteIntegral
      refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) h
      rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)

theorem integrable_one_add_pow_of_gaussian_tail {X : Ω → ℝ} (hX : Measurable X) (hX₀ : ∀ ω, 0 ≤ X ω)
    {K C : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    (hTail : ∀ r ≥ K, P {ω | r < X ω} ≤ ENNReal.ofReal (C * Real.exp (-(r / K) ^ 2)))
    (n : ℕ) : Integrable (fun ω ↦ (1 + X ω) ^ n) P := by
  have hI := ((integrable_const (1 : ℝ)).add (integrable_pow_of_gaussian_tail hX hX₀ hK hC hTail n)).const_mul
    ((2 : ℝ) ^ n)
  apply Integrable.mono' hI ((measurable_const.add hX).pow_const n).aestronglyMeasurable
  refine .of_forall fun ω ↦ ?_
  have hx := hX₀ ω
  change ‖(1 + X ω) ^ n‖ ≤ 2 ^ n * (1 + X ω ^ n)
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases h : X ω ≤ 1
  · exact (pow_le_pow_left₀ (by positivity) (show 1 + X ω ≤ 2 by linarith) n).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (pow_nonneg hx _)))
  · have h' : 1 + X ω ≤ 2 * X ω := by linarith [le_of_not_ge h]
    have h'' := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + X ω) h' n
    rw [mul_pow] at h''
    exact h''.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))

end Moments

end PAM4D
