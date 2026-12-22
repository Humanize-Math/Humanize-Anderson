import Critical.LoopKineticSlope

/-! Continuity of the directional symbol under small anisotropic
perturbations, including frequencies of size comparable to the cutoff. -/
noncomputable section
namespace Critical.TwoLoop.Return.Kinetic
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology
set_option maxHeartbeats 285000
local notation "I" => Grid 4
variable {a b d R τ η ε L ℓ C : ℝ} {Q G H : KineticMatrix}

theorem green_error (ht : 0 < τ) (ha : 0 < a) (hb : 0 < b) (hh : b/2 ≤ a)
    (he : 0 ≤ η) (h : |a-b| ≤ 4*η*b) :
    |cutoffGreenSymbol τ a - cutoffGreenSymbol τ b| ≤ 8*η*τ ∧
    |freeHeatSymbol τ a - freeHeatSymbol τ b| ≤ 8*η := by
  have hp := cutoffGreenSymbol_pos ht hb
  have hc : |a-b| * cutoffGreenSymbol τ b ≤ 4*η*b*cutoffGreenSymbol τ b :=
    mul_le_mul_of_nonneg_right h hp.le
  have hi := green_relative ht ha hb
  constructor
  · refine le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hh
      (abs_nonneg _)).trans (hi.trans (hc.trans ?_))) (half_pos hb)
    exact (mul_le_mul_of_nonneg_left (cutoffGreenSymbol_le_time (τ := τ) hb)
      (by positivity : 0 ≤ 4*η*b)).trans_eq (by ring)
  have hy : cutoffGreenSymbol τ b*b ≤ 1 := by
    rw [cutoffGreenSymbol_mul_mass hb]
    exact sub_le_self _ (Real.exp_pos _).le
  have hz : |a-b| * cutoffGreenSymbol τ b ≤ 4*η := by
    refine hc.trans ?_
    rw [show 4*η*b*cutoffGreenSymbol τ b = 4*η*(cutoffGreenSymbol τ b*b) by ring]
    exact mul_le_of_le_one_right (by positivity) hy
  have h₁ := cutoffGreenSymbol_mul_mass (τ := τ) ha
  have h₂ := cutoffGreenSymbol_mul_mass (τ := τ) hb
  rw [show freeHeatSymbol τ a - freeHeatSymbol τ b =
      (b-a)*cutoffGreenSymbol τ b - (cutoffGreenSymbol τ a-cutoffGreenSymbol τ b)*a
      by linarith only [h₁,h₂]]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos ha,abs_sub_comm b a]
  linarith only [hz,hi]

theorem ratio_error (ha : 0 < a) (hb : 0 < b) (hh : b/2 ≤ a)
    (h : |a-b| ≤ 4*η*b) (hr : 0 ≤ R) (hd : |d| ≤ 4*R*b) :
    |d/a-d/b| ≤ 32*R*η := by
  rw [show d/a-d/b = (d/a)*((b-a)/b) by field_simp;ring,
    abs_mul,abs_div (b-a),abs_of_pos hb,abs_sub_comm b a]
  exact (mul_le_mul (ratio_bound ha hh hr hd) ((div_le_iff₀ hb).mpr h) (by positivity)
    (by positivity)).trans_eq (by ring)

theorem slope_error (ht : 0 < τ) (ha : 0 < a) (hb : 0 < b) (hh : b/2 ≤ a)
    (he : 0 ≤ η) (h : |a-b| ≤ 4*η*b) (hr : 0 ≤ R) (hd : |d| ≤ 4*R*b) :
    |slope τ a d-slope τ b d| ≤ 160*R*η*τ := by
  obtain ⟨hg,hf⟩ := green_error ht ha hb hh he h
  let f (z : ℝ) := τ * freeHeatSymbol τ z - cutoffGreenSymbol τ z
  have hc : |f a-f b| ≤ 16*η*τ := by
    unfold f
    rw [sub_sub_sub_comm,← mul_sub]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos ht]
    linarith only [hg,mul_le_mul_of_nonneg_left hf ht.le]
  have hi : |f b| ≤ τ := by
    unfold f
    rw [abs_of_nonpos (sub_nonpos.mpr (heat_le τ hb))]
    have hp : 0 < freeHeatSymbol τ b := Real.exp_pos _
    linarith only [mul_pos ht hp,cutoffGreenSymbol_le_time (τ := τ) hb]
  rw [show slope τ a d-slope τ b d = (f a-f b)*(d/a) + f b*(d/a-d/b)
    by unfold slope f;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hc (ratio_bound ha hh hr hd) (abs_nonneg _) (by positivity))
    (mul_le_mul hi (ratio_error ha hb hh h hr hd) (abs_nonneg _) ht.le)).trans_eq (by ring)

end Critical.TwoLoop.Return.Kinetic
