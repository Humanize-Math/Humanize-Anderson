import Critical.ClockProfileBills

/-! Only the uncorrected matrix trace has to be sharp at the initial endpoint. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}



variable {n : ℕ} {index : ℕ → ℕ} {time : ℕ → ℝ}




open Return.Difference

variable {c t : ℝ}

theorem shift_square (hc : 1000000 ≤ c) :
    2/c^12 ≤ 1/64 ∧ 428*(2/c^12)^2 ≤ 1/c^16 ∧
    4*(4*(1/c^8)*(2*(2/c^12))) ≤ 1/c^16 := by
  have hh : 1 ≤ c := by linarith only [hc]
  have hp := zero_lt_one.trans_le hh
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 64)]
    linarith only [hc,le_self_pow₀ hh (by decide : (12:ℕ) ≠ 0)]
  constructor
  · rw [show 428*(2/c^12)^2 = (1712/c^8)/c^16 by field_simp; ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_one (by positivity)]
    linarith only [hc,le_self_pow₀ hh (by decide : (8:ℕ) ≠ 0)]
  · rw [show 4*(4*(1/c^8)*(2*(2/c^12))) = (64/c^4)/c^16 by field_simp; ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_one (by positivity)]
    linarith only [hc,le_self_pow₀ hh (by decide : (4:ℕ) ≠ 0)]

theorem shift_initial (hc : 1000000 ≤ c) (hg : 0 < Real.sqrt G.det)
    (hu : matrixCube G (1/8)) (hG : matrixCube G (1/c^8))
    (hZ : ∀ i k, |shift r j t i k| ≤ 2/c^12) (hT : |(shift r j t).trace| ≤ 512/c^16) :
    |terminal r j G t| ≤ 256/c^16 := by
  have hp := Real.sqrt_pos.mp hg
  obtain ⟨hl,hh,hq⟩ := shift_square hc
  let Z := shift r j t
  let V := G⁻¹*Z
  have he : G*V = Z := by
    rw [show V = G⁻¹*Z from rfl,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.ne'),Matrix.one_mul]
  have h₀ := relative_size le_rfl hu he hZ
  have h₁ := trace_cost_entry (fun i k => perturb_entry hG h₀ i k)
  rw [he] at h₁
  have h₂ : |terminal r j G t - V.trace/4| ≤ 1/c^16 :=
    (shift_bound hg hu hZ hl).1.trans hh
  have h₃ := h₁.trans hq
  change |Z.trace| ≤ 512/c^16 at hT
  rw [abs_le]
  simp only [div_eq_mul_inv] at hT h₂ h₃ ⊢
  constructor <;> linarith only [abs_le.mp hT,abs_le.mp h₂,abs_le.mp h₃,
    show 0 ≤ (c^16)⁻¹ by positivity]

theorem shift_size (he : ∀ k, M r j (-k) t = M r j k t)
    (hh : ∀ i l, |M r j 0 t - M r j (direction i l) t| ≤ 1/c^12) :
    ∀ i k, |shift r j t i k| ≤ 2/c^12 := by
  have hd (i l) : |diff (fun k => M r j k t) i l| ≤ 1/c^12 := by
    simp only [diff,he,add_self_div_two,abs_div,abs_of_pos (zero_lt_one.trans_le unit_range.1)]
    exact (div_le_self (abs_nonneg _) unit_range.1).trans (hh i l)
  intro i k
  have h₀ := hd i k
  have h₁ := hd i i
  have h₂ := hd k k
  simp only [shift,matrix,Matrix.of_apply,Critical.Coordinates.extract]
  simp only [div_eq_mul_inv] at h₀ h₁ h₂ ⊢
  split
  · linarith only [h₁,show 0 ≤ (c^12)⁻¹ by positivity]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₀,abs_le.mp h₁,abs_le.mp h₂,
    show 0 ≤ (c^12)⁻¹ by positivity]

end Critical.TwoLoop.Physical
