import Critical.InitialScreen

/-! Section 12. Along the critical window the half-width of the
physical shooting interval tends to infinity. Bounded translations
in units of the observation width stay inside every fixed margin. -/
noncomputable section
namespace Critical.MassBox
open PAM4D FixedMass Filter Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {φ : UnitTorusMollifier}

/-- The critical tuning keeps the squared strength away from zero. -/
private theorem strength_lower {u : ℝ} :
    ∀ᶠ i in Cutoff.approach u, 2 * Real.pi^2 / 3 ≤ i.strength^2 := by
  have he := (Cutoff.tendsto_iff.mp
    (show Tendsto id (Cutoff.approach u) (Cutoff.approach u) from tendsto_id)).2
  filter_upwards [he.eventually (ge_mem_nhds zero_lt_one),
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (u+1))] with i hi hl
  change Cutoff.error u i ≤ 1 at hi
  unfold Cutoff.error at hi
  have hy : i.y ≤ 3*i.length := by
    linarith only [hi,hl,i.length_pos,Real.log_le_sub_one_of_pos i.length_pos]
  rw [Cutoff.y,div_le_iff₀ (sq_pos_of_pos i.coupling_pos)] at hy
  apply le_of_mul_le_mul_right _ i.length_pos
  linarith only [hy]

theorem offset_tendsto {u : ℝ} (b : MassBox φ) :
    Tendsto b.offset (Cutoff.approach u) atTop := by
  have hk : 0 < b.M * (2 * Real.pi^2 / 3) := mul_pos b.pos.2.1 (by positivity)
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [strength_lower, Cutoff.length_tendsto.eventually
    (eventually_ge_atTop (A/(b.M * (2 * Real.pi^2 / 3))))] with i hi hl
  have hL := i.length_pos
  have he : i.length ≤ 1/i.ε := by
    rw [← show Real.exp i.length = 1/i.ε from Real.exp_log (one_div_pos.mpr i.positive)]
    linarith only [Real.add_one_le_exp i.length]
  calc
    A ≤ b.M * (2 * Real.pi^2 / 3) * i.length := by
      rw [mul_comm]
      exact (div_le_iff₀ hk).mp hl
    _ ≤ b.M * i.strength^2 * i.length := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi b.pos.2.1.le) hL.le
    _ = b.M * i.variance * i.length^2 := by
      change _ = b.M * (i.strength / Real.sqrt i.length)^2 * i.length^2
      rw [div_pow,Real.sq_sqrt hL.le]
      field_simp
      ring
    _ ≤ b.M * i.variance * (1/i.ε)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hL.le he 2) (mul_nonneg b.pos.2.1.le i.variance_pos.le)
    _ = b.offset i := by rw [div_pow,one_pow,← mul_div_assoc,mul_one,offset]

theorem displace {u : ℝ} (b : MassBox φ) {c : ℝ} (hc : c < 1) (R : ℝ) :
    ∀ᶠ i in Cutoff.approach u, ∀ x : ℝ, |x-1| ≤ c*b.offset i →
      ∀ a : ℝ, |a| ≤ R → |x+i.width*a-1| < b.offset i := by
  have hw : Tendsto (fun i => i.width*R) (Cutoff.approach u) (𝓝 0) := by
    simpa only [zero_mul] using (Cutoff.width_tendsto (u := u)).mul_const R
  filter_upwards [hw.eventually (gt_mem_nhds zero_lt_one),
    b.offset_tendsto.eventually (eventually_ge_atTop (1/(1-c)))] with i hi ho
  intro x hx a ha
  have hd := (div_le_iff₀ (sub_pos.mpr hc)).mp ho
  have hs : |i.width*a| < 1 := by
    rw [abs_mul,abs_of_pos i.width_pos]
    exact (mul_le_mul_of_nonneg_left ha i.width_pos.le).trans_lt hi
  rw [show x+i.width*a-1 = (x-1)+i.width*a by ring]
  exact (abs_add_le _ _).trans_lt (by linarith only [hd,hx,hs])

end Critical.MassBox

