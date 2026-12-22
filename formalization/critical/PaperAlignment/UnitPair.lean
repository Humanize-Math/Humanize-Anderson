import PaperAlignment.UnitAverage

noncomputable section
namespace Critical.Collar.Units
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology LocalAverage General
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {Ω : Type*} [MeasurableSpace Ω] {b c : Sample Ω} {ω : Ω}
  {P E W : UnitTorusOperator} {σ a t C K g x r v : ℝ}
  {M H : Hamiltonian} {χ : Cut}

theorem pull_apply (hr : 0 < r) (u : UnitTorusDomain) :
    pull r W ((r:ℂ) • (u : UnitTorusL2)) = W u := by
  have hc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [pull,ContinuousLinearMap.smul_apply,map_smul,Complex.ofReal_inv,inv_smul_smul₀ hc]

theorem pull_solution (hr : 0 < r) {u : UnitTorusDomain} {f : UnitTorusL2}
    (h : add ((r:ℂ) • M) W u = f) : add M (pull r W) ((r:ℂ) • u) = f := by
  change M ((r:ℂ) • u) + pull r W ((r:ℂ) • (u:UnitTorusL2)) = f
  rw [map_smul,pull_apply hr]
  exact h

theorem pull_amplitude (hr : 0 < r) (u : UnitTorusDomain) (f : UnitTorusL2) :
    amplitude E (pull r W) t ((r:ℂ) • (u:UnitTorusL2)) f =
      r*amplitude E W (t/r) u f := by
  rw [amplitude,amplitude,pull_apply hr,map_smul,_root_.norm_smul (r:ℂ) _,Complex.norm_real,Real.norm_of_nonneg hr.le,
    mul_pow]
  conv_rhs => lhs;rw [← Real.sqrt_sq hr.le]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp
  ring

theorem pull_difference (hr : 0 < r) (X Y : UnitTorusOperator) (f k : UnitTorusL2) :
    ‖⟪k,(pull r X - pull r Y) f⟫_ℂ‖ = r⁻¹*‖⟪k,(X-Y) f⟫_ℂ‖ := by
  rw [pull,pull,← smul_sub,ContinuousLinearMap.smul_apply,inner_smul_right,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]

theorem paired (b c : Sample Ω) (ω : Ω) (hr : 0 < r) (htr : t ≤ r)
    (hs : 0 < σ) (hW : Dissipative W σ) (hw : RealShift W)
    (ht : 0 < t) (hg : 0 < g) (hc : 0 ≤ C) (hk : 0 ≤ K) (hp : ‖P‖ ≤ 1) (hm : ‖W‖ ≤ 3)
    (ha : 0 ≤ a) (hu : t*a ≤ 1)
    (hM : ∀ u, M (unitTorusDomainConjugation u) = unitTorusL2Conjugation (M u))
    (hE : ∀ u, E (unitTorusL2Conjugation u) = unitTorusL2Conjugation (E u))
    (s : Zone M P t C)
    (d : Zone (pencil b ω P (g/t) 0 x) P t C)
    (d' : Zone (pencil c ω P (g/t) 0 x) P t C)
    (h : Frame d s H χ a K E) (h' : Frame d' s H χ a K E)
    {f k : UnitTorusL2} (hreal : unitTorusL2Conjugation k = k)
    (u z : UnitTorusDomain) (hf : add ((r:ℂ) • M) W u = f) (hz : add ((r:ℂ) • M) W z = k) :
    ‖⟪k,(scaled c ω P g t r W x - scaled b ω P g t r W x) f⟫_ℂ‖ ≤
      (120*(C+2)^2 * Frame.cost C K ^ 2) * (t/r)⁻¹ *
        amplitude E W (t/r) u f * amplitude E W (t/r) z k *
        (loss W σ ^ 3 + ‖localQ c ω P g t r W x‖ + ‖localQ b ω P g t r W x‖) := by
  have hm' : t*‖pull r W‖ ≤ 3 := by
    rw [pull_norm hr,← mul_assoc,← div_eq_mul_inv]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hr).mpr htr)).trans hm
  have hb := General.collar b c ω (div_pos hs hr) (pull_dissipative hr hW) (pull_real hw)
    ht hg hc hk hp hm' ha hu hM hE s d d' h h' hreal _ _ (pull_solution hr hf) (pull_solution hr hz)
  simp only [Submodule.coe_smul_of_tower,
    pull_amplitude hr,pull_amplitude hr,pull_loss hr hs] at hb
  rw [scaled,scaled,pull_difference hr,localQ_eq hr ht,localQ_eq hr ht]
  refine (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hr.le)).trans_eq ?_
  field_simp
  <;> ring

end Critical.Collar.Units
