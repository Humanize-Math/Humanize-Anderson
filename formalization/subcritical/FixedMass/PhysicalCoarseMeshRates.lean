import FixedMass.CoreStripPhysicalRates

/-! Numerical scales of the actual coarse mesh: microscopic relative
side (L^{-20}), box side (L^2) mesh cells and logarithmic
conditioning radii. -/

open Filter Function
open scoped Topology

noncomputable section
namespace FixedMass

theorem coarse_mesh_amplitude_rate {L B : ℝ} (hL : 1 ≤ L) (hB : 0 ≤ B) :
    (L^(-20 : ℝ))^2*(2*(B*Real.log L))^4*((⌈L^2⌉₊ : ℕ) : ℝ)^4 ≤
      ((2*B)^4*2^4)*(1+Real.log L)^4*L^(-32 : ℝ) := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hSq : 1 ≤ L^2 := one_le_pow₀ hL
  have hBox : ((⌈L^2⌉₊ : ℕ) : ℝ) ≤ 2*L^2 := by
    have h := (Nat.ceil_lt_add_one (sq_nonneg L)).le
    linarith only [h,hSq]
  have hLog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hLp : 2*(B*Real.log L) ≤ (2*B)*(1+Real.log L) := by nlinarith only [hB]
  rw [mul_assoc ((L^(-20 : ℝ))^2)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (by positivity) hLp 4)
    (pow_le_pow_left₀ (by positivity) hBox 4) (by positivity) (by positivity))
    (sq_nonneg (L^(-20 : ℝ)))).trans_eq ?_
  rw [← Real.rpow_mul_natCast hL₀.le,show (2*L^2)^4 = (2:ℝ)^4*L^8 by ring,← Real.rpow_natCast L 8]
  have hScale : L^((-20 : ℝ)*(2 : ℕ))*L^((8 : ℕ) : ℝ) = L^(-32 : ℝ) := by
    rw [← Real.rpow_add hL₀]
    congr 1
    norm_num
  rw [← hScale]
  push_cast
  ring

private theorem coarse_exp_log_le_rpow {L γ B p : ℝ} (hL : 1 ≤ L) (hγ : p ≤ γ*B) :
    Real.exp (-γ*(B*Real.log L)) ≤ L^(-p) := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hL)]
  apply Real.exp_le_exp.mpr
  calc
    _ = -(γ*B)*Real.log L := by ring
    _ ≤ -p*Real.log L := mul_le_mul_of_nonneg_right (neg_le_neg hγ) (Real.log_nonneg hL)
    _ = _ := mul_comm _ _

theorem coarse_mesh_error_rate {L γ B D : ℝ} (hL : 1 ≤ L) (hB : 0 ≤ B)
    (hγB : 65 ≤ γ*B) (hγD : 65 ≤ γ*D) :
    (L^(-20 : ℝ))⁻¹^2*(Real.exp (-γ*(B*Real.log L)) +
      (2*(B*Real.log L))^4*Real.exp (-γ*(D*Real.log L))) ≤
      (1+(2*B)^4)*(1+Real.log L)^4*L^(-25 : ℝ) := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hLog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hLog₁ : 1 ≤ (1+Real.log L)^4 := one_le_pow₀ (le_add_of_nonneg_right hLog)
  have hLp : 2*(B*Real.log L) ≤ (2*B)*(1+Real.log L) := by nlinarith only [hB]
  have hE₁ := coarse_exp_log_le_rpow hL hγB
  have hE₂ := coarse_exp_log_le_rpow hL hγD
  have hScale : (L^(-20 : ℝ))⁻¹^2 = L^(40 : ℝ) := by
    rw [← Real.rpow_neg hL₀.le,← Real.rpow_mul_natCast hL₀.le]
    congr 1
    norm_num
  rw [hScale]
  refine (mul_le_mul_of_nonneg_left (add_le_add (hE₁.trans (le_mul_of_one_le_left (by positivity) hLog₁))
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hLp 4) hE₂ (Real.exp_nonneg _) (by positivity))) (by positivity)).trans_eq ?_
  rw [← show L^(40 : ℝ)*L^(-65 : ℝ) = L^(-25 : ℝ) by
    rw [← Real.rpow_add hL₀]; congr 1; norm_num]
  ring

theorem coarse_mesh_strip_rate {L A : ℝ} {s : ℕ} (hL : 1 ≤ L)
    (hs : (s : ℝ) ≤ A*(1+Real.log L)) :
    (s : ℝ)/((⌈L^2⌉₊ : ℕ) : ℝ) ≤ A*(1+Real.log L)*L^(-2 : ℝ) := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have h := Nat.le_ceil (L^2)
  have hB : 0 < ((⌈L^2⌉₊ : ℕ) : ℝ) := (sq_pos_of_pos hL₀).trans_le h
  calc
    _ ≤ (s : ℝ)/(L^2) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sq_pos_of_pos hL₀) h
    _ ≤ (A*(1+Real.log L))/(L^2) := div_le_div_of_nonneg_right hs (sq_nonneg _)
    _ = _ := by rw [Real.rpow_neg hL₀.le,show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast,div_eq_mul_inv]

theorem eventually_coarse_mesh_error_absorbs_logPower (A : ℝ) (p : ℕ) :
    ∀ᶠ L : ℝ in atTop, A*(1+Real.log L)^p*L^(-25 : ℝ) ≤ L^(-20 : ℝ) := by
  have h := (tendsto_coarse_logPower_mul_rpow p (show (1 : ℝ)/4 ≤ 5 by norm_num)).const_mul A
  rw [mul_zero] at h
  filter_upwards [eventually_gt_atTop (0 : ℝ),h.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with L hL hSmall
  have hScale : L^(-25 : ℝ) = L^(-5 : ℝ)*L^(-20 : ℝ) := by
    rw [← Real.rpow_add hL]
    congr 1
    norm_num
  rw [hScale,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (by simpa only [mul_assoc] using hSmall)

set_option maxHeartbeats 850000 in
theorem eventually_coarse_mesh_log_tilts (θ c B : ℝ) (p : ℕ) (hc : 0 ≤ c) (hB : 0 ≤ B) :
    ∀ᶠ L : ℝ in atTop, ∀ {z a d : ℝ}, 0 < z → z ≤ 1 → 0 ≤ a →
      a ≤ B*(1+Real.log L)^p*L^(-32 : ℝ) → 0 ≤ d → d ≤ L^(-20 : ℝ) →
      let h := Real.sqrt L
      let u := θ*L*z
      let η := L⁻¹
      2 < h ∧ |(1-2/h)⁻¹*u| * a ≤ η ∧ |(c*(h*u))| * a ≤ η ∧ |h*u| * d ≤ η := by
  have hBox := (tendsto_coarse_tilt_amplitude_envelope B p).const_mul ((2+c)*|θ|)
  rw [mul_zero] at hBox
  have hErr := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 17 by norm_num)).const_mul |θ|
  rw [mul_zero] at hErr
  filter_upwards [eventually_ge_atTop (16 : ℝ),hBox.eventually_le_const (show (0 : ℝ) < 1 by norm_num),
    hErr.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with L hL hBox hErr
  intro z a d hz hz₁ ha ha' hd hd' h u η
  have hL₁ : 1 ≤ L := (by norm_num : (1:ℝ) ≤ 16).trans hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hSqrt : Real.sqrt (16 : ℝ) = 4 := by
    rw [← show (4:ℝ)^2 = 16 by norm_num,Real.sqrt_sq (by norm_num)]
  have hh : 4 ≤ h := by simpa only [h,hSqrt] using Real.sqrt_le_sqrt hL
  have hh₂ : 2 < h := (by norm_num : (2:ℝ) < 4).trans_le hh
  have hhL : h ≤ L := by
    change Real.sqrt L ≤ L
    exact (Real.sqrt_le_iff).mpr ⟨hL₀.le,by nlinarith only [mul_nonneg hL₀.le (sub_nonneg.mpr hL₁)]⟩
  have hp₀ : 0 ≤ (1-2/h)⁻¹ := by
    have hQ : 2/h ≤ 1 := (div_le_one (by positivity : 0 < h)).mpr hh₂.le
    exact inv_nonneg.mpr (sub_nonneg.mpr hQ)
  have hp : (1-2/h)⁻¹ ≤ 2 := by
    have hQ : 2/h ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < h)).mpr (by linarith only [hh])
    rw [inv_le_comm₀ (by linarith only [hQ]) (by norm_num : (0:ℝ) < 2)]
    norm_num
    linarith only [hQ]
  have hu : |u| ≤ |θ| * L := by
    dsimp only [u]
    rw [abs_mul,abs_mul,abs_of_pos hL₀,abs_of_pos hz]
    exact mul_le_of_le_one_right (by positivity) hz₁
  have hhU : |h*u| ≤ |θ| * L^2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ h)]
    exact (mul_le_mul hhL hu (abs_nonneg _) hL₀.le).trans_eq (by ring)
  have hU₀ : |(1-2/h)⁻¹*u| ≤ (2+c)*|θ| * L^2 := by
    rw [abs_mul,abs_of_nonneg hp₀]
    refine (mul_le_mul hp hu (abs_nonneg _) (by norm_num)).trans ?_
    exact (mul_le_mul (show 2 ≤ 2+c by linarith only [hc])
      (mul_le_mul_of_nonneg_left (show L ≤ L^2 by nlinarith only [mul_nonneg hL₀.le (sub_nonneg.mpr hL₁)])
        (abs_nonneg θ)) (by positivity) (by positivity)).trans_eq (by ring)
  have hU₁ : |c*(h*u)| ≤ (2+c)*|θ| * L^2 := by
    rw [abs_mul,abs_of_nonneg hc]
    exact (mul_le_mul (show c ≤ 2+c by linarith) hhU (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hAtilt : ((2+c)*|θ| * L^2)*a ≤ η := by
    change _ ≤ L⁻¹
    rw [← one_div L]
    apply (le_div_iff₀ hL₀).2
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha' (show 0 ≤ (2+c)*|θ| * L^2 by positivity)) hL₀.le
    refine h.trans ?_
    calc
      _ = (2+c)*|θ| * (L^3*(B*(1+Real.log L)^p*L^(-32 : ℝ))) := by ring
      _ ≤ _ := hBox
  have hDtilt : |θ| * L^2*d ≤ η := by
    change _ ≤ L⁻¹
    rw [← one_div L]
    apply (le_div_iff₀ hL₀).2
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd' (show 0 ≤ |θ| * L^2 by positivity)) hL₀.le
    have hF : L^2*L^(-20 : ℝ)*L = L^(-17 : ℝ) := by
      rw [← Real.rpow_natCast L 2,← Real.rpow_add hL₀]
      nth_rw 2 [← Real.rpow_one L]
      rw [← Real.rpow_add hL₀]
      congr 1
      norm_num
    refine h.trans ?_
    calc
      _ = |θ| * (L^2*L^(-20 : ℝ)*L) := by ring
      _ ≤ _ := by rwa [hF]
  exact ⟨hh₂,(mul_le_mul_of_nonneg_right hU₀ ha).trans hAtilt,
    (mul_le_mul_of_nonneg_right hU₁ ha).trans hAtilt,(mul_le_mul_of_nonneg_right hhU hd).trans hDtilt⟩

end FixedMass
