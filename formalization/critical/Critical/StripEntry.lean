import Critical.StripRecord
import Critical.RadialCutoff

/-! Initial physical coordinates on the entire shooting interval.
Their conversion to a record recovers exactly the incoming cutoff. -/
noncomputable section
namespace Critical.Trajectory.Body
open PAM4D FixedMass Filter Set Shooting
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 240000
variable {β J N c : ℝ} {i : Cutoff} {φ : UnitTorusMollifier}

theorem entry_strength (i : Cutoff) :
    (entry i c).2.1 * Real.sqrt i.length = i.strength :=
  div_mul_cancel₀ _ (Real.sqrt_pos.mpr i.length_pos).ne'

theorem entry_scale (i : Cutoff) : Real.exp (-i.length) = i.ε := by
  rw [Real.exp_neg,Cutoff.length,logCutoff,
    Real.exp_log (one_div_pos.mpr i.positive),one_div,inv_inv]

theorem entry_inside (hc : Record.Corridor i.length i)
    (hu : |c| ≤ 2*Real.exp (2*i.length)) : Inside i.length (entry i c) := by
  refine ⟨?_,hu,?_⟩
  · rw [entry_strength]
    refine ⟨?_,hc.strength⟩
    have hh := hc.upper
    rw [Cutoff.y,div_le_iff₀ (sq_pos_of_pos i.coupling_pos)] at hh
    apply (sq_le_sq₀ Real.pi_pos.le i.coupling_pos.le).mp
    apply le_of_mul_le_mul_left _ i.length_pos
    linarith only [hh]
  change ‖(0:Lifts.MatrixData)‖ ≤ _
  norm_num

theorem entry_valid (b : MassBox φ) (hb : 0 < β) (hj : b.M < J) (u : ℝ) :
    ∀ᶠ i in Cutoff.approach u, ∀ c ∈ points (b.ends i), Safe β J i.length (entry i c) := by
  filter_upwards [Chart.terminal_corridor,Seed.defect (by positivity : 0 < 2*β/1000),
    Shield.Method.Vary.interval_width b u] with i hc hx hu
  intro c he
  refine ⟨entry_inside hc (hu c he),?_,?_,?_⟩
  · rw [entry_scale]
    exact Shield.Method.Vary.box_width φ b i hj he
  · rw [initial,Matrix.det_one,Real.sqrt_one,mul_one]
    have hy : 2*Real.pi^2/(entry i c).2.1^2 = i.y := by
      rw [i.reciprocal,inv_pow,div_eq_mul_inv]
      rfl
    rwa [hy]
  change ‖(0:Lifts.MatrixData)‖ ≤ _
  rw [norm_zero]
  positivity

theorem entry_cut (hp : 0 < i.length) (h : Inside i.length (entry i c)) :
    (record hp (entry i c)).i = i := by
  rw [exact_record hp _ h]
  change cut (entry i c) hp h = i
  suffices ∀ a b : Cutoff, a.ε = b.ε → a.strength = b.strength → a = b from
    this (cut (entry i c) hp h) i (entry_scale i) (entry_strength (c := c) i)
  rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ rfl rfl
  rfl

end Critical.Trajectory.Body
