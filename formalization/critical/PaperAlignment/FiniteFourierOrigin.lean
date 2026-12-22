import PaperAlignment.FiniteFourierCutoff
import Critical.LoopAsymptotic

/-! Isotropic normalization of the Euclidean integral and the existing
growing-torus comparison. The profile uses T = ℓ², so its additive
constant is divided by two inside the length-scale logarithm. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 650000
local notation "X" => Coordinates 4
local notation "P" => ℝ × X

variable (m : UnitTorusMollifier) {T t : ℝ}

theorem clipped_origin (hT : 1 ≤ T) :
    clipped m T origin = Real.pi^2 * triangle (weight (blend m)) T := by
  have ht := zero_lt_one.trans_le hT
  have hQ : origin ∈ cube := mem_ball_self (by norm_num)
  have he := clipped_integrable m hT hQ
  obtain ⟨hl,hr⟩ := subinterval ht (weight_int (blend m) (show 0 < 2*T by positivity))
  unfold clipped laplace
  unfold loMeasure at he ⊢
  rw [integral_prod _ he,triangle,← cap_split ht ht.le hl hr,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  have ha (p : X) : term exponent (fun z => cap T z.1 * lo m z) origin (t,p) =
      cap T t * (lo m (t,p) * Real.exp (-rad (t,p))) := by
    rw [term_value,show Matrix.of origin = (1:KineticMatrix) by rfl,matrixForm_one]
    simp only [rad,neg_mul,mul_assoc]
  simp_rw [ha]
  rw [integral_const_mul,lo_inner m ht'.1]
  ring

def profilePart (m : UnitTorusMollifier) :=
  ((physical_profile (blend m)).asymptotic).choose

theorem profilePart_limit :
    Tendsto (fun T => triangle (weight (blend m)) T - Real.log T) atTop (𝓝 (profilePart m)) :=
  ((physical_profile (blend m)).asymptotic).choose_spec.1

theorem profilePart_error (hT : 1 ≤ T) :
    |triangle (weight (blend m)) T - (Real.log T + profilePart m)| ≤
      2 * (blend m).radius^2/T :=
  ((physical_profile (blend m)).asymptotic).choose_spec.2 T hT

theorem clipped_origin_limit :
    Tendsto (fun T => clipped m T origin - Real.pi^2 * Real.log T)
      atTop (𝓝 (Real.pi^2 * profilePart m)) := by
  refine ((profilePart_limit m).const_mul (Real.pi^2)).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
  rw [clipped_origin m ht,mul_sub]

theorem profile_torus_explicit {L T : ℝ} (hL : 0 < L) (hx : (blend m).radius ≤ L/2)
    (ht : 1 ≤ T) (hu : 2*T ≤ L^2) :
    |triangle (torusWeight (blend m) L) T - (Real.log T + profilePart m)| ≤
      2*((imageCost+1)/L^2)*T + 2*(blend m).radius^2/T := by
  have hp := zero_lt_one.trans_le ht
  have hi := torus_int (blend m) hL hx (show 0 < 2*T by positivity) hu
  have hj := weight_int (blend m) (show 0 < 2*T by positivity)
  refine (abs_sub_le _ (triangle (weight (blend m)) T) _).trans
    (add_le_add (triangle_compare hp hi hj ?_) (profilePart_error m ht))
  exact fun _ hh => torus_error (blend m) hL hx hh.1 (hh.2.trans hu)

theorem finite_torus_explicit {L ℓ : ℝ} (hL : 0 < L) (hx : 8*m.radius ≤ L)
    (ht : 1 ≤ ℓ) (hu : 2*ℓ^2 ≤ L^2) :
    |isotropic m L ℓ - (d₀ * Real.log ℓ + profilePart m / (4*Real.pi^2))| ≤
      (2*((imageCost+1)/L^2)*ℓ^2 + 32*m.radius^2/ℓ^2) / (4*Real.pi^2) := by
  have hh := profile_torus_explicit m hL (by change 4*m.radius ≤ _;linarith only [hx])
    (one_le_pow₀ ht) hu
  rw [Real.log_pow,Nat.cast_ofNat,show 2*(blend m).radius^2 = 32*m.radius^2 by
    change 2*(4*m.radius)^2 = _;ring] at hh
  rw [isotropic,d₀,show 1/(2*Real.pi^2)*Real.log ℓ = 2*Real.log ℓ/(4*Real.pi^2) by ring,
    ← add_div,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 4*Real.pi^2)]
  exact div_le_div_of_nonneg_right hh (by positivity)

theorem identity_part_explicit {L ℓ : ℝ} (hL : 0 < L) (hx : 8*m.radius ≤ L)
    (ht : 1 ≤ ℓ) (hu : 2*ℓ^2 ≤ L^2) :
    |isotropic m L ℓ - d₀ * (Real.log ℓ + profilePart m / 2)| ≤
      2*((imageCost+1)/L^2)*ℓ^2 + 32*m.radius^2/ℓ^2 := by
  rw [mul_add, show d₀ * (profilePart m / 2) = profilePart m / (4*Real.pi^2)
    by unfold d₀; ring]
  have hh := image_nonneg
  exact (finite_torus_explicit m hL hx ht hu).trans
    (div_le_self (by positivity) (by nlinarith only [Real.two_le_pi]))

theorem matrix_part_explicit {L ℓ η D : ℝ} {Q G : KineticMatrix}
    (hL : 0 < L) (hx : 8*m.radius ≤ L) (ht : 1 ≤ ℓ) (hu : 2*ℓ^2 ≤ L^2)
    (he : 0 ≤ η) (hη : η ≤ 1/32) (hQ : matrixCube Q η) (hG : matrixCube G η)
    (hd : 0 < D) (hi : D ≤ 1) (ha : D * Real.sqrt G.det = d₀) :
    HasSum (lattice m L⁻¹ ((L⁻¹*ℓ)^2) Q) (sumZ m L⁻¹ ((L⁻¹*ℓ)^2) Q) ∧
    |sumZ m L⁻¹ ((L⁻¹*ℓ)^2) Q - D*(Real.log ℓ + profilePart m / 2)| ≤
      budget m L ℓ η (profilePart m / 2) := by
  have hh : η ≤ 1/8 := by linarith only [hη]
  obtain ⟨hs,hz⟩ := sum_compare m he hh hQ hL hx (zero_lt_one.trans_le ht) hu
  have hc := det_coefficient he hη hG hd hi ha
  have hf := combine he hh d₀_range.2 d₀_range.1.le hc
    (identity_part_explicit m hL hx ht hu) hz
  refine ⟨hs,hf.trans ?_⟩
  unfold budget
  have hl := abs_add_le (Real.log ℓ) (profilePart m / 2)
  rw [abs_of_nonneg (Real.log_nonneg ht)] at hl
  apply add_le_add _ (mul_le_mul_of_nonneg_left hl (by positivity))
  exact le_of_eq (by ring)

end Critical.TwoLoop.Return.FinitePart
end

