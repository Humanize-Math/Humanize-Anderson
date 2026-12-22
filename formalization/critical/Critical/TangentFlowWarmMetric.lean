import Critical.TangentFlowWarmIncrement


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmMetricFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

open TwoLoop.Return.Difference (axis)
variable {G : KineticMatrix} {s : ℝ} {Q : Measure UnitTorus}

private theorem unitKernelMode_single (i : Fin 4) (x : UnitTorus) :
    torusOperatorModeFn 1 (Pi.single i (1 : ℤ)) x = fourier (1 : ℤ) (x i) := by
  simp only [torusOperatorModeFn, inv_one, one_pow, Complex.ofReal_one, one_mul]
  rw [Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem dist_axis (i : Fin 4) (x : UnitTorus) :
    dist (x i) 0 ≤ ‖χ (axis i) x - 1‖ := by
  rw [character_read, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj, axis, unitKernelMode_single]
  let z : ℂ := fourier (1 : ℤ) (x i)
  let d := dist (x i) (0 : AddCircle (1 : ℝ))
  have hd₀ : 0 ≤ d := dist_nonneg
  have hd : d ≤ 1 / 2 := by
    dsimp only [d]
    rw [dist_zero_right]
    simpa only [abs_one] using AddCircle.norm_le_half_period (1 : ℝ) (x := x i) one_ne_zero
  have hLower : 2 * d ≤ Real.sin (Real.pi * d) := by
    have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hd₀) (by linarith only [mul_le_mul_of_nonneg_left hd Real.pi_pos.le])
    convert h using 1
    field_simp [Real.pi_ne_zero]
    ring
  have hGauge := unitCutoffGauge_eq_sin_dist (0 : UnitTorus) x (1 : ℝ) i
  change ((1 - (fourier 1 (x i - (0 : AddCircle (1 : ℝ)))).re) / 2) / (1 : ℝ) ^ 2 =
    Real.sin (Real.pi * d) ^ 2 / (1 : ℝ) ^ 2 at hGauge
  rw [sub_zero] at hGauge
  change ((1 - z.re) / 2) / (1 : ℝ) ^ 2 = Real.sin (Real.pi * d) ^ 2 / (1 : ℝ) ^ 2 at hGauge
  have hZ : Complex.normSq z = 1 := by
    rw [← Complex.sq_norm, show ‖z‖ = 1 from Circle.norm_coe _, one_pow]
  have hDsq : ‖z - 1‖ ^ 2 = 4 * Real.sin (Real.pi * d) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    rw [Complex.normSq_apply] at hZ
    norm_num at hGauge
    nlinarith only [hGauge,hZ]
  have hLower₂ := pow_le_pow_left₀ (mul_nonneg (by norm_num) hd₀) hLower 2
  apply (sq_le_sq₀ hd₀ (norm_nonneg _)).1
  change d ^ 2 ≤ ‖z - 1‖ ^ 2
  rw [hDsq]
  nlinarith only [hLower₂,sq_nonneg d]

private theorem fourth_point (z : UnitTorus) :
    dist z 0 ^ 4 ≤ ∑ i : Fin 4, ‖χ (axis i) z-1‖^4 := by
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i : Fin 4 => dist (z i) (0 : AddCircle (1 : ℝ)))
  have he : dist z 0 ≤ dist (z i) (0 : AddCircle (1 : ℝ)) :=
    (dist_pi_le_iff dist_nonneg).2 hi
  refine (pow_le_pow_left₀ dist_nonneg (he.trans (dist_axis i z)) 4).trans ?_
  exact Finset.single_le_sum (f:=fun i => ‖χ (axis i) z-1‖^4)
    (fun j _ => by positivity) (Finset.mem_univ _)

theorem weight_moment [IsProbabilityMeasure Q] (hG : matrixCube G (1/8)) (hs : 0 < s)
    (h : ∀ k, (∫ x, χ k x ∂Q) = (freeHeatSymbol s (rate G k) : ℂ)) :
    (∫ z, charWeight s z ∂Q) ≤ 2000000*s := by
  have hi (i : Fin 4) : Integrable (fun z => ‖χ (axis i) z-1‖^4) Q :=
    (((char_cont _).sub continuous_const).norm.pow _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (∫ z, dist z 0 ^ 4 ∂Q) ≤ 786432*s^2 := by
    have hc : Continuous (fun z : UnitTorus => dist z 0 ^ 4) := by fun_prop
    refine le_trans (integral_mono
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_finset_sum _ (fun i _ => hi i)) fourth_point) ?_
    rw [integral_finset_sum _ (fun i _ => hi i)]
    refine (Finset.sum_le_sum (fun i _ => char_moment hG hs h i)).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)
  have hu : Continuous (charWeight s) := by unfold charWeight;fun_prop
  have hv : Continuous (fun z : UnitTorus => dist z 0 ^ 4) := by fun_prop
  have ht := hv.integrable_of_hasCompactSupport (μ:=Q) (HasCompactSupport.of_compactSpace _)
  refine (integral_mono
    (hu.integrable_of_hasCompactSupport (μ:=Q) (HasCompactSupport.of_compactSpace _))
    ((integrable_const (2*s)).add ((ht.const_mul 2).div_const s))
    (show ∀ z, charWeight s z ≤ 2*s+2*dist z 0 ^ 4/s from ?_)).trans ?_
  · intro z
    unfold charWeight
    have hr : dist z 0 ^ 4 / s - 2*dist z 0 ^ 4/s ≤ s - dist z 0 ^ 2 := by
      rw [← sub_div,div_le_iff₀ hs]
      nlinarith only [sq_nonneg (s - dist z 0 ^ 2),sq_nonneg s,
        sq_nonneg (dist z 0 ^ 2)]
    linarith only [hr]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) ((ht.const_mul _).div_const _),
    integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,integral_div,integral_const_mul]
  rw [← le_sub_iff_add_le',div_le_iff₀ hs]
  nlinarith only [he,sq_nonneg s]

end Warm

end Critical.Tangent.Cubic
