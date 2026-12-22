import Critical.TangentSlotNearPrimitive

noncomputable section
namespace Critical.Tangent.Even
open Filter

/-- A moment order proportional to the logarithmic cutoff pays for the number of cells,
while the Gaussian cost after taking roots still grows only linearly. -/
theorem choose_order : ∀ᶠ A : ℝ in atTop, ∃ p : ℕ, 256 ≤ 2*p ∧ ((2*p:ℕ):ℝ) ≤ A ∧
    2 + linearPair p*2 ≤ A ∧ Real.exp (8*A/(2*p)) ≤ A := by
  let L := 8 + 8 * Turn.stop * Real.exp (1/2)
  have he := Turn.stop_nonneg
  have hL : 8 ≤ L := le_add_of_nonneg_right (by positivity)
  have hp : 0 < 2*L := by linarith
  filter_upwards [eventually_ge_atTop (256*(2*L)), eventually_ge_atTop (Real.exp (8*L))]
    with A ha hb
  let p := ⌈A/(2*L)⌉₊
  have hlo : A ≤ (p:ℝ)*(2*L) := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hu : (p:ℝ)*L ≤ A := by
    have hu : (p:ℝ) < A/(2*L)+1 := Nat.ceil_lt_add_one
      (div_nonneg (by linarith) hp.le)
    have hh := (lt_div_iff₀ hp).mp (show (p:ℝ)-1 < A/(2*L) by linarith only [hu])
    linarith only [hh,ha,hL]
  have hw : (256:ℝ) ≤ p := le_of_mul_le_mul_right (ha.trans hlo) hp
  have hq : 256 ≤ p := by exact_mod_cast hw
  refine ⟨p,by omega,?_,?_,(Real.exp_le_exp.mpr ?_).trans hb⟩
  · push_cast
    nlinarith only [hL,hu,hw]
  · unfold linearPair
    push_cast
    unfold L at hu
    linarith only [hu,hw]
  · exact (div_le_iff₀ (by linarith only [hw])).mpr (by linarith only [hlo])

end Critical.Tangent.Even

