import Critical.AnnulusFreeGradientTwinRitz
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout Decay
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance annulusTwinDriftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
variable {a : RealAxis.HeatSymbol} {d : Kinetic} {s w δ κ E R : ℝ} {S : Set UnitTorus}
  {A H : Hamiltonian} {f : UnitTorusL2}


/-- Local comparison allowing a bounded potential change on the ball,
with no norm bound on either potential outside the ball. -/
theorem Medium.Localize.twin_drift {p q : Medium a d (w^2) δ} (hp : p.Localize κ)
    (hq : q.Localize κ) (hd : 0 < δ) {x : UnitTorus} {F D : ℝ}
    (hf : ‖Decay.weight (shell x w κ R) f‖ ≤ E)
    (hF : ‖f‖ ≤ F) (hD : 0 ≤ D)
    (he : ∀ u : UnitTorusDomain, Screen.Supported u (testing R x) →
      w^2*‖p.U (u:UnitTorusL2) - q.U (u:UnitTorusL2)‖ ≤ D*‖(u:UnitTorusL2)‖) :
    ‖p.step.R f - q.step.R f‖ ≤ 5*(w^2*(2*E/δ + D*(F+2*E)/δ^2)) := by
  have hE := (norm_nonneg _).trans hf
  have hF' := (norm_nonneg _).trans hF
  have hw : 0 < w^2 := p.step.pos
  have h : 2*‖Decay.weight (shell x w κ R) f‖^2/δ ≤ δ*(2*E/δ)^2 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hf 2) (by norm_num : (0:ℝ) ≤ 2)) hd.le).trans ?_
    rw [div_pow, ← mul_div_assoc, sq δ, mul_div_mul_left _ _ hd.ne']
    exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg E]) hd.le
  have gate {A : Hamiltonian} (r : Stage a A (w^2) δ)
      (u : UnitTorusDomain) (hu : Screen.Supported u (testing R x))
      (hs : ‖(u:UnitTorusL2) - r.R f‖ ≤ w^2*(2*E/δ)) :
      ‖p.U (u:UnitTorusL2) - q.U (u:UnitTorusL2)‖ ≤ δ*(2*E/δ + D*(F+2*E)/δ^2) := by
    have hg : ‖r.R f‖ ≤ w^2/δ*F :=
      (r.R.le_opNorm f).trans (mul_le_mul (r.inverse_bound hd) hF (norm_nonneg _) (by positivity))
    have hb : ‖(u:UnitTorusL2)‖ ≤ w^2*(2*E/δ)+w^2/δ*F :=
      calc
        _ = ‖((u:UnitTorusL2)-r.R f)+r.R f‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add hs hg)
    apply le_of_mul_le_mul_left _ hw
    refine (he u hu).trans ((mul_le_mul_of_nonneg_left hb hD).trans ?_)
    rw [mul_add δ,mul_add (w^2) (δ*(2*E/δ))]
    refine le_add_of_nonneg_of_le (by positivity) (le_of_eq ?_)
    field_simp
    ring
  refine p.step.twin_residual q.step hd (by positivity) (le_add_of_nonneg_right (by positivity))
    (hp x R f h) (hq x R f h) ?_ ?_
  · intro u hu hs
    change ‖(d.D u + p.U (u:UnitTorusL2)) - (d.D u + q.U (u:UnitTorusL2))‖ ≤ _
    rw [add_sub_add_left_eq_sub]
    exact gate p.step u hu hs
  · intro u hu hs
    change ‖(d.D u + p.U (u:UnitTorusL2)) - (d.D u + q.U (u:UnitTorusL2))‖ ≤ _
    rw [add_sub_add_left_eq_sub]
    exact gate q.step u hu hs

end Critical.Shield.Alarm
