import FixedMass.RareRayleighScales

open Filter Function MeasureTheory PAM4D
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

theorem relativeRadius_lim (d : RareRayleighScales) (j : ℕ) :
    Tendsto (fun n ↦ Real.sqrt (d.τ j n)/(d.L n)⁻¹) atTop (𝓝 (d.η j)) := by
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp (d.hs j)
  rw [Real.sqrt_sq (d.hη₀ j).le] at hh
  refine hh.congr fun n ↦ ?_
  change Real.sqrt ((d.L n)^2*d.τ j n) = Real.sqrt (d.τ j n)/(d.L n)⁻¹
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (d.hL₀ n).out.le,div_inv_eq_mul,mul_comm]

/-- At every small prescribed relative radius a scale in the preceding
physical screening history is available within a fixed factor. -/
theorem exists_eventually_rate_comparable_earlier_radius (d : RareRayleighScales)
    {A R s : ℝ} (hA : 1 ≤ A) (hR : 0 < R) (hs : 0 < s) {i : ℕ}
    (hScale : 2*R*s ≤ d.η i) (hRatio : ∀ j, d.η j ≤ A*d.η (j+1)) :
    ∃ j ≥ i, ∀ᶠ n in atTop,
      R*(s/d.L n) ≤ Real.sqrt (d.τ j n) ∧
        Real.sqrt (d.τ j n) ≤ (4*A)*R*(s/d.L n) ∧
        Real.sqrt (d.τ j n) ≤ 1 ∧ 2*Real.pi*Real.sqrt (d.τ j n) ≤ 1 := by
  classical
  let G := 2*R*s
  have hG : 0 < G := by dsimp only [G]; positivity
  have hTail : Tendsto (fun k : ℕ ↦ d.η (i+k)) atTop (𝓝 0) := by
    have hh : Tendsto (fun k : ℕ ↦ k+i) atTop atTop :=
      (tendsto_add_atTop_iff_nat i).mpr (show Tendsto (id : ℕ → ℕ) atTop atTop from tendsto_id)
    exact (d.hη.comp hh).congr fun k ↦ congrArg d.η (Nat.add_comm k i)
  have he : ∃ k, d.η (i+k) < G := (hTail.eventually (Iio_mem_nhds hG)).exists
  have hPos : 0 < Nat.find he := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hh := Nat.find_spec he
    rw [hz,Nat.add_zero] at hh
    exact (not_lt_of_ge hScale) hh
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hPos.ne'
  let j := i+k
  have hLo : G ≤ d.η j := le_of_not_gt (Nat.find_min he (by omega : k < Nat.find he))
  have hHi : d.η j < A*G := by
    have hh := Nat.find_spec he
    rw [hk,Nat.add_succ] at hh
    exact (hRatio j).trans_lt (mul_lt_mul_of_pos_left hh (zero_lt_one.trans_le hA))
  have hRs : R*s < d.η j := (show R*s < G by dsimp only [G]; nlinarith only [mul_pos hR hs]).trans_le hLo
  have hUpper : d.η j < (4*A)*R*s := by
    refine hHi.trans ?_
    dsimp only [G]
    have ha := mul_pos (mul_pos (zero_lt_one.trans_le hA) hR) hs
    nlinarith only [ha]
  let ρ (n : ℕ) := Real.sqrt (d.τ j n)
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp (d.raw_time_lim j)
  have hπ := hρ.const_mul (2*Real.pi)
  rw [mul_zero] at hπ
  refine ⟨j,Nat.le_add_right _ _,?_⟩
  have hLen := d.relativeRadius_lim j
  filter_upwards [hLen.eventually (Ioi_mem_nhds hRs),hLen.eventually (Iio_mem_nhds hUpper),
    hρ.eventually_le_const zero_lt_one,hπ.eventually_le_const zero_lt_one]
    with n hlo hhi hρ₁ hρPi
  have hn := (d.hL₀ n).out
  refine ⟨?_,?_,hρ₁,hρPi⟩
  · rw [← mul_div_assoc]
    exact (div_le_iff₀ hn).mpr (by simpa only [div_inv_eq_mul] using hlo.le)
  · rw [← mul_div_assoc]
    exact (le_div_iff₀ hn).mpr (by simpa only [div_inv_eq_mul] using hhi.le)

end RareRayleighScales
end FixedMass
