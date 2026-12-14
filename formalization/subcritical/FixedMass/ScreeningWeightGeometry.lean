import FixedMass.ScreeningCutoffLipschitz
import FixedMass.ScreeningWeightedInverse

/-! Smooth periodic distances with a smooth large-distance truncation. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 650000

def unitScreeningSmoothDistance (z₀ : UnitTorus) (r : ℝ) : C(UnitTorus, ℝ) :=
  ⟨fun z => Real.sqrt (r ^ 2 + ∑ j : Fin 4, unitCutoffGauge z₀ 1 z j),
    Real.continuous_sqrt.comp (continuous_const.add (continuous_finset_sum _ fun j _ =>
      continuous_unitCutoffGauge z₀ 1 j))⟩

private theorem unitScreeningSmoothDistance_smooth (z₀ : UnitTorus) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (fun x => unitScreeningSmoothDistance z₀ r (torusProjection4 1 x)) := by
  have h (j : Fin 4) : ContDiff ℝ ∞ (fun x => unitCutoffGauge z₀ 1 (torusProjection4 1 x) j) := by
    simp_rw [unitCutoffGauge_projection]
    norm_num
    exact (Real.contDiff_sin.comp (contDiff_const.mul ((contDiff_apply ℝ ℝ j).sub contDiff_const))).pow 2
  have hS : ContDiff ℝ ∞ (fun x => r ^ 2 + ∑ j : Fin 4, unitCutoffGauge z₀ 1 (torusProjection4 1 x) j) :=
    contDiff_const.add (ContDiff.sum fun j _ => h j)
  exact hS.sqrt (fun x => (add_pos_of_pos_of_nonneg (sq_pos_of_pos hr)
    (Finset.sum_nonneg fun j _ => unitCutoffGauge_nonneg z₀ _ _ j)).ne')

theorem unitScreeningSmoothDistance_bounds (z₀ z : UnitTorus) {r : ℝ} (hr : 0 < r) :
    2 * dist z z₀ ≤ unitScreeningSmoothDistance z₀ r z ∧
      unitScreeningSmoothDistance z₀ r z ≤ r + 2 * Real.pi * dist z z₀ := by
  let d := dist z z₀
  let G := ∑ j : Fin 4, unitCutoffGauge z₀ 1 z j
  have hG : 0 ≤ G := Finset.sum_nonneg fun j _ => unitCutoffGauge_nonneg z₀ z 1 j
  have hGd : G ≤ 4 * (Real.pi * d) ^ 2 := by
    have h (j : Fin 4) : unitCutoffGauge z₀ 1 z j ≤ (Real.pi * d) ^ 2 := by
      have h := closedBall_subset_unitGaugeCube z₀ zero_lt_one (dist_nonneg : 0 ≤ d)
        (Metric.mem_closedBall.mpr (show dist z z₀ ≤ d from le_rfl)) j
      simpa only [one_pow, div_one, mul_pow] using h
    simpa using Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => h j)
  have hGd₀ : 2 * d ≤ Real.sqrt G := by
    have h : z ∈ unitGaugeCube z₀ 1 G := fun j =>
      Finset.single_le_sum (fun k _ => unitCutoffGauge_nonneg z₀ z 1 k) (Finset.mem_univ j)
    have hD := Metric.mem_closedBall.mp (unitGaugeCube_subset_closedBall z₀ zero_lt_one hG h)
    change 2 * d ≤ _
    linarith only [hD]
  change 2 * d ≤ Real.sqrt (r ^ 2 + G) ∧ Real.sqrt (r ^ 2 + G) ≤ r + 2 * Real.pi * d
  constructor
  · exact hGd₀.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg r)))
  · apply (Real.sqrt_le_left (by positivity)).2
    have hP : 0 ≤ Real.pi * d := mul_nonneg Real.pi_pos.le dist_nonneg
    nlinarith only [hGd,mul_nonneg hr.le hP]

private def smoothDistanceCap (s : ℝ) : ℝ := s / Real.sqrt (1 + s ^ 2)

private theorem smoothDistanceCap_smooth : ContDiff ℝ ∞ smoothDistanceCap := by
  have h : ContDiff ℝ ∞ (fun s : ℝ => 1 + s ^ 2) := contDiff_const.add (contDiff_id.pow 2)
  have hRoot : ContDiff ℝ ∞ (fun s : ℝ => Real.sqrt (1 + s ^ 2)) := h.sqrt (fun _ => by positivity)
  exact contDiff_id.div hRoot (fun _ => by positivity)

private theorem smoothDistanceCap_bounds {s : ℝ} (hs : 0 ≤ s) (hS : s ^ 2 ≤ 5) :
    s / 3 ≤ smoothDistanceCap s ∧ smoothDistanceCap s ≤ s := by
  have hRoot₀ : 0 < Real.sqrt (1 + s ^ 2) := by positivity
  have hRoot₁ : 1 ≤ Real.sqrt (1 + s ^ 2) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (le_add_of_nonneg_right (sq_nonneg s) : (1 : ℝ) ≤ 1 + s ^ 2)
  have hRoot₃ : Real.sqrt (1 + s ^ 2) ≤ 3 :=
    (Real.sqrt_le_left (by norm_num)).2 (by linarith only [hS])
  exact ⟨div_le_div_of_nonneg_left hs hRoot₀ hRoot₃, div_le_self hs hRoot₁⟩

private theorem smoothDistanceCap_deriv_uniform (s : ℝ) : |deriv smoothDistanceCap s| ≤ 1 := by
  let w := Real.sqrt (1 + s ^ 2)
  have hw : 0 < w := by dsimp only [w]; positivity
  have hW : w ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hw₁ : 1 ≤ w := by
    simpa only [w, Real.sqrt_one] using Real.sqrt_le_sqrt
      (le_add_of_nonneg_right (sq_nonneg s) : (1 : ℝ) ≤ 1 + s ^ 2)
  have hVar : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * s) s := by
    simpa using ((hasDerivAt_id s).pow 2).const_add 1
  have hRoot := hVar.sqrt (by positivity : 1 + s ^ 2 ≠ 0)
  have h := (hasDerivAt_id s).div hRoot hw.ne'
  have hId : deriv smoothDistanceCap s = (w ^ 3)⁻¹ := by
    change deriv (fun t : ℝ => id t / Real.sqrt (1 + t ^ 2)) s = _
    rw [h.deriv]
    change (1 * w - s * (2 * s / (2 * w))) / w ^ 2 = _
    field_simp [hw.ne']
    nlinarith only [hW,congrArg (fun u : ℝ => u * w) hW]
  rw [hId, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hw.le _))]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hw₁)

def screeningDistanceWeight (z₀ : UnitTorus) (r κ : ℝ) : C(UnitTorus, ℝ) :=
  ⟨fun z => κ / r * smoothDistanceCap (unitScreeningSmoothDistance z₀ r z),
    continuous_const.mul (smoothDistanceCap_smooth.continuous.comp (unitScreeningSmoothDistance z₀ r).continuous)⟩

theorem screeningDistanceWeight_smooth (z₀ : UnitTorus) {r : ℝ} (hr : 0 < r) (κ : ℝ) :
    ContDiff ℝ ∞ (fun x => screeningDistanceWeight z₀ r κ (torusProjection4 1 x)) :=
  contDiff_const.mul (smoothDistanceCap_smooth.comp (unitScreeningSmoothDistance_smooth z₀ hr))

theorem screeningDistanceWeight_bounds (z₀ z : UnitTorus) {r κ : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hκ : 0 ≤ κ) :
    (κ / r) * (2 * dist z z₀ / 3) ≤ screeningDistanceWeight z₀ r κ z ∧
      screeningDistanceWeight z₀ r κ z ≤ (κ / r) * (r + 2 * Real.pi * dist z z₀) := by
  have hDist : unitScreeningSmoothDistance z₀ r z ^ 2 ≤ 5 := by
    have hGauge (j : Fin 4) : unitCutoffGauge z₀ 1 z j ≤ 1 := by
      rw [unitCutoffGauge_eq_sin_dist, one_pow, div_one]
      exact Real.sin_sq_le_one _
    have hS : ∑ j : Fin 4, unitCutoffGauge z₀ 1 z j ≤ 4 := by
      simpa using Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => hGauge j)
    change Real.sqrt _ ^ 2 ≤ _
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg r) (Finset.sum_nonneg fun j _ => unitCutoffGauge_nonneg z₀ z 1 j))]
    have h := pow_le_one₀ hr.le hr₁ (n := 2)
    linarith only [h,hS]
  obtain ⟨hLo,hHi⟩ := unitScreeningSmoothDistance_bounds z₀ z hr
  obtain ⟨hL,hU⟩ := smoothDistanceCap_bounds (Real.sqrt_nonneg _) hDist
  exact ⟨mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hLo (by norm_num)).trans hL) (div_nonneg hκ hr.le),
    mul_le_mul_of_nonneg_left (hU.trans hHi) (div_nonneg hκ hr.le)⟩

private theorem unitScreeningSmoothDistance_directional (z₀ z : UnitTorus) {r : ℝ} (hr : 0 < r) (i : Fin 4) :
    ∃ D : ℝ, |D| ≤ Real.pi ∧ HasDerivAt (fun t : ℝ => unitScreeningSmoothDistance z₀ r
      (torusProjection4 1 (torusRepresentative4 1 z + t • (Pi.single i (1 : ℝ) : Coordinates 4)))) D 0 := by
  let d : Coordinates 4 := Pi.single i (1 : ℝ)
  let x := torusRepresentative4 1 z
  let y := torusRepresentative4 1 z₀
  let s := x i - y i
  let S := r ^ 2 + ∑ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (x j - y j)) ^ 2
  have hS : 0 < S := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let W (t : ℝ) := S + Real.sin (Real.pi * (s + t)) ^ 2
  have hW (t : ℝ) : 0 < W t := add_pos_of_pos_of_nonneg hS (sq_nonneg _)
  have hProfile (t : ℝ) : unitScreeningSmoothDistance z₀ r (torusProjection4 1 (x + t • d)) = Real.sqrt (W t) := by
    change Real.sqrt (r ^ 2 + ∑ j : Fin 4, unitCutoffGauge z₀ 1 (torusProjection4 1 (x + t • d)) j) = _
    simp_rw [unitCutoffGauge_projection, one_pow, div_one]
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
    congr 1
    have hRest : (∑ j ∈ Finset.univ.erase i,
        Real.sin (Real.pi * ((x + t • d) j - y j)) ^ 2) =
        ∑ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (x j - y j)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [d, Pi.smul_apply, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
    rw [hRest, show (x + t • d) i - y i = s + t by simp [d,s,Pi.smul_apply]; ring]
    dsimp only [W,S]
    ring
  have hLinear : HasDerivAt (fun t : ℝ => Real.pi * (s + t)) Real.pi 0 := by
    simpa only [hasDerivAt_id, mul_one] using ((hasDerivAt_id (0 : ℝ)).const_add s).const_mul Real.pi
  have hRaw : HasDerivAt W (2 * Real.sin (Real.pi * s) * Real.cos (Real.pi * s) * Real.pi) 0 := by
    have h := ((Real.hasDerivAt_sin (Real.pi * (s + 0))).comp 0 hLinear).pow 2 |>.const_add S
    convert h using 1 <;> (simp [W,Function.comp_def]; ring)
  let D := (2 * Real.sin (Real.pi * s) * Real.cos (Real.pi * s) * Real.pi) / (2 * Real.sqrt (W 0))
  refine ⟨D,?_,?_⟩
  · have hRoot : |Real.sin (Real.pi * s)| ≤ Real.sqrt (W 0) := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      simp only [W, add_zero]
      exact le_add_of_nonneg_left hS.le
    dsimp only [D]
    rw [abs_div, abs_of_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (hW 0))),
      div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.2 (hW 0))), abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos Real.pi_pos]
    have h := mul_le_of_le_one_right (abs_nonneg (Real.sin (Real.pi * s))) (Real.abs_cos_le_one (Real.pi * s))
    nlinarith only [mul_le_mul_of_nonneg_left (h.trans hRoot) (show 0 ≤ 2 * Real.pi by positivity)]
  · have hD := hRaw.sqrt (hW 0).ne'
    change HasDerivAt (fun t : ℝ => unitScreeningSmoothDistance z₀ r (torusProjection4 1 (x + t • d))) D 0
    rw [funext hProfile]
    exact hD

theorem exists_screeningDistanceWeight_jet_bound : ∃ A : ℝ, 0 ≤ A ∧
    ∀ z₀ : UnitTorus, ∀ {r κ : ℝ}, 0 < r → 0 ≤ κ → ∀ i x,
      ‖unitCutoffJet (⟨fun z => (screeningDistanceWeight z₀ r κ z : ℂ),
        Complex.continuous_ofReal.comp (screeningDistanceWeight z₀ r κ).continuous⟩) i 1 x‖ ≤ A * κ / r := by
  refine ⟨Real.pi,Real.pi_pos.le,?_⟩
  intro z₀ r κ hr hκ i z
  let ψ := screeningDistanceWeight z₀ r κ
  let Ψ : C(UnitTorus, ℂ) := ⟨fun z => (ψ z : ℂ), Complex.continuous_ofReal.comp ψ.continuous⟩
  let x := torusRepresentative4 1 z
  let e : Coordinates 4 := Pi.single i (1 : ℝ)
  let g (t : ℝ) := unitScreeningSmoothDistance z₀ r (torusProjection4 1 (x + t • e))
  have hSm : ContDiff ℝ ∞ (fun z => Ψ (torusProjection4 1 z)) :=
    Complex.ofRealCLM.contDiff.comp (screeningDistanceWeight_smooth z₀ hr κ)
  obtain ⟨D,hD,hg⟩ := unitScreeningSmoothDistance_directional z₀ z hr i
  have hg' : HasDerivAt g D 0 := hg
  have hCap := ((smoothDistanceCap_smooth.differentiable (by simp)).differentiableAt
    (x := g 0)).hasDerivAt.comp 0 hg'
  have hM : HasDerivAt (fun t : ℝ => Ψ (torusProjection4 1 (x + t • e)))
      (((κ / r) * (deriv smoothDistanceCap (g 0) * D) : ℝ) : ℂ) 0 :=
    ((hCap.const_mul (κ / r))).ofReal_comp
  have hJet := smoothDirectionalJet_hasDerivAt e x hSm 0 0
  simp only [smoothDirectionalJet, zero_smul, add_zero] at hJet
  have hEq : unitCutoffJet Ψ i 1 z = (((κ / r) * (deriv smoothDistanceCap (g 0) * D) : ℝ) : ℂ) :=
    hJet.unique hM
  change ‖unitCutoffJet Ψ i 1 z‖ ≤ _
  rw [hEq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hκ hr.le)]
  have hCap' := smoothDistanceCap_deriv_uniform (g 0)
  calc
    _ ≤ (κ / r) * (1 * Real.pi) := mul_le_mul_of_nonneg_left
      (mul_le_mul hCap' hD (abs_nonneg _) (by positivity)) (div_nonneg hκ hr.le)
    _ = _ := by ring

end FixedMass
