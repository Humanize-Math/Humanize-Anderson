import Critical.AnnulusFreeGradientTwinRitz
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout Decay
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance annulusTwinGainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
variable {a : RealAxis.HeatSymbol} {d : Kinetic} {s w δ κ E R : ℝ} {S : Set UnitTorus}
  {A H : Hamiltonian} {f : UnitTorusL2}



/-- The two sources agree. Both the localized variational error and
the perturbation of the Hamiltonian are measured at the same scale. -/
theorem Stage.twin_gain (p : Stage a A s δ) (q : Stage a H s δ)
    {ε D F b : ℝ} (hd : 0 < δ) (hε : 0 ≤ ε) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hu : E ≤ 1) (hf : ‖f‖ ≤ F) (hb : b ≤ δ*(ε*E)^2)
    (h : Local.Ritz a A s b S Set.univ f) (h' : Local.Ritz a H s b S Set.univ f)
    (he : ∀ u, Screen.Supported u S → s*‖A u - H u‖ ≤ D*E*‖(u:UnitTorusL2)‖) :
    ‖p.R f - q.R f‖ ≤ s*(5*(ε+D*(ε+F/δ)/δ)*E) := by
  have hs := p.pos
  have hF := (norm_nonneg _).trans hf
  have raise {L : Hamiltonian} (r : Local.Ritz a L s b S Set.univ f) :
      Local.Ritz a L s (δ*(ε*E)^2) S Set.univ f := by
    intro u hu hi
    obtain ⟨v,hv,hv'⟩ := r u hu hi
    exact ⟨v,hv,hv'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb hs.le))⟩
  let c := ε+D*(ε+F/δ)/δ
  have hc : ε*E ≤ c*E := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) hE
  have gate {L : Hamiltonian} (r : Stage a L s δ)
      (u : UnitTorusDomain) (hsu : Screen.Supported u S)
      (hr : ‖(u:UnitTorusL2) - r.R f‖ ≤ s*(ε*E)) :
      ‖A u - H u‖ ≤ δ*(c*E) := by
    have hg : ‖r.R f‖ ≤ s/δ*F :=
      (r.R.le_opNorm f).trans (mul_le_mul (r.inverse_bound hd) hf (norm_nonneg _) (by positivity))
    have ht : ‖(u:UnitTorusL2)‖ ≤ s*ε+s/δ*F :=
      calc
        _ = ‖((u:UnitTorusL2)-r.R f)+r.R f‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add
          (hr.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hε hu) hs.le)) hg)
    apply le_of_mul_le_mul_left _ hs
    refine (he u hsu).trans ((mul_le_mul_of_nonneg_left ht (mul_nonneg hD hE)).trans ?_)
    calc
      _ = s*(δ*(D*(ε+F/δ)/δ*E)) := by field_simp; ring
      _ ≤ _ := by
        unfold c
        gcongr
        exact le_add_of_nonneg_left hε
  refine (p.twin_residual q hd (mul_nonneg hε hE) hc (raise h) (raise h')
    (gate p) (gate q)).trans_eq ?_
  unfold c
  ring

end Critical.Shield.Alarm
