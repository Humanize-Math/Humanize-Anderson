import Critical.LoopScaleCancel

/-! Initial kinetic readings in the anisotropic reference metric.
All frequencies of squared length at most 1024 are covered. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => Grid 4
local notation "X" => Coordinates 4
variable {t τ η ε L ℓ C N T : ℝ} {Q : KineticMatrix} {k d : I}

variable (m : UnitTorusMollifier)
theorem jet_difference (ht : 0 ≤ τ) (he : 0 ≤ η) (hu : η ≤ 1/8) (hQ : matrixCube Q η)
    (hd : Short d) (hi : Summable (fun k => |change m ε k|)) :
    |readJet m ε τ Q d - readJet m ε τ 1 d| ≤
      (9600000*τ^2*(Real.sqrt τ+η))*(∑' k, |change m ε k|) := by
  have hh : matrixCube Q (1/8) := fun i j => (hQ i j).trans hu
  have hs := (readJet_sum m ht hh hd hi).sub (readJet_sum m ht Kinetic.identity_cube hd hi)
  have he' (k : I) : |green Q τ k d * change m ε k - green 1 τ k d * change m ε k| ≤
      9600000*τ^2*(Real.sqrt τ+η)*|change m ε k| := by
    rw [← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (wide_error ht he hu hQ k hd) (abs_nonneg _)
  have hz := hi.hasSum.mul_left (9600000*τ^2*(Real.sqrt τ+η))
  exact abs_le.mpr ⟨hasSum_le (fun k => (abs_le.mp (he' k)).1) hz.neg hs,
    hasSum_le (fun k => (abs_le.mp (he' k)).2) hs hz⟩

theorem small_error (hn : 4096 ≤ N) (hl : N ≤ L) (ht : 1 ≤ ℓ)
    (hu : ℓ^8 ≤ Real.sqrt N) (hc : 0 < C) :
    let τ := (L⁻¹*ℓ)^2
    9600000*τ^2*(Real.sqrt τ+2/Real.sqrt N)*(L^4*C) ≤ 28800000*C/ℓ^2 := by
  have hp := zero_lt_one.trans_le ht
  have hN : 0 < N := by linarith
  have hL : 0 < L := hN.trans_le hl
  have h₀ : Real.sqrt N ≤ N := by
    have hh : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hn])
    nlinarith only [Real.sq_sqrt hN.le,hh]
  have h₁ : ℓ^6*(L⁻¹*ℓ) ≤ 1 := by
    rw [mul_left_comm,inv_mul_le_iff₀ hL,mul_one,← pow_succ]
    exact (pow_le_pow_right₀ ht (by decide : 7 ≤ 8)).trans (hu.trans (h₀.trans hl))
  have h₂ : ℓ^6*(2/Real.sqrt N) ≤ 2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [(pow_le_pow_right₀ ht (by decide : 6 ≤ 8)).trans hu]
  dsimp only
  rw [Real.sqrt_sq (by positivity : 0 ≤ L⁻¹*ℓ),le_div_iff₀ (by positivity)]
  have he : 9600000*((L⁻¹*ℓ)^2)^2*(L⁻¹*ℓ+2/Real.sqrt N)*(L^4*C)*ℓ^2 =
      9600000*C*(ℓ^6*(L⁻¹*ℓ)+ℓ^6*(2/Real.sqrt N)) := by field_simp;ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hc.le]

theorem uniform_jet :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℝ in atTop,
      ∀ {L ℓ : ℝ} {Q : KineticMatrix} {d : I}, N ≤ L → 1 ≤ ℓ → ℓ^8 ≤ Real.sqrt N →
      matrixCube Q (2/Real.sqrt N) → Short d →
      |readJet m L⁻¹ ((L⁻¹*ℓ)^2) Q d| ≤ B/ℓ^2 := by
  obtain ⟨C,hC,h⟩ := change_cost m
  obtain ⟨R,hR⟩ := eventually_atTop.1 h
  have hp := price_pos m hC
  refine ⟨28800000*C+price m C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4096:ℝ),eventually_ge_atTop R,
    eventually_ge_atTop (2*(pair m).radius)] with N hn hr hx
  intro L ℓ Q d hl ht hu hQ hd
  have hL : 0 < L := by linarith only [hn,hl]
  have hN : 0 < N := by linarith only [hn]
  have hs : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hn])
  have he : 2/Real.sqrt N ≤ 1/8 :=
    (div_le_iff₀ (by linarith only [hs])).mpr (by linarith only [hs])
  obtain ⟨hi,hb⟩ := hR L (hr.trans hl)
  have ht' : (ℓ^2)^2 ≤ L := by
    rw [← pow_mul]
    have h₀ : Real.sqrt N ≤ N := by nlinarith only [Real.sq_sqrt hN.le,hs]
    exact (pow_le_pow_right₀ ht (by decide : 2*2 ≤ 8)).trans (hu.trans (h₀.trans hl))
  have hh := cancel m hL (by linarith only [hx,hl]) (one_le_pow₀ ht) ht' hd hC hi hb
  rw [← mul_pow] at hh
  have hz := jet_difference m (sq_nonneg (L⁻¹*ℓ)) (by positivity) he hQ hd hi
  have hc := (hz.trans (mul_le_mul_of_nonneg_left hb (by positivity))).trans
    (small_error hn hl ht hu hC)
  rw [add_div,abs_le]
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp hc]

end Critical.TwoLoop.Return.Difference
