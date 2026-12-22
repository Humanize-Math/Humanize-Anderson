import Critical.TransitEndProjection

/-! Recover a supported trial from the scalar loss in a Dirichlet compression. -/
noncomputable section
namespace Critical.Shield.Local
open FixedMass PAM4D MeasureTheory Filter Readout VaryMatrix
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance transitEndTailInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

variable {a : RealAxis.HeatSymbol} {A T : Hamiltonian}
    {t δ r K ε : ℝ} {S : Set UnitTorus} {p : UnitTorusL2}
    {u v : UnitTorusDomain}


theorem Ritz.approx (h : Ritz a A t ε S Set.univ p) (ht : 0 < t)
    (hd : 0 < δ) (he : 0 ≤ ε) (hg : Screen.Lower a (Screen.form A) t δ)
    (hs : ∀ u v : UnitTorusDomain, ⟪A u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A v⟫_ℂ)
    (hv : op a A t v = p) :
    ∃ u : UnitTorusDomain, Screen.Supported u S ∧
        ‖(v:UnitTorusL2) - (u:UnitTorusL2)‖ ≤ t * Real.sqrt (ε/δ) := by
  obtain ⟨u,hu,hu'⟩ : ∃ u, Screen.Supported u S ∧
      trial a A t p v ≤ trial a A t p u + ε*t := by
    rcases le_or_gt (trial a A t p v) 0 with h₁|h₁
    · obtain ⟨u,hu,hu'⟩ := zero a A t S p
      refine ⟨u,hu,?_⟩
      linarith only [hu',h₁,mul_nonneg he ht.le]
    · exact h v (.of_forall fun _ h => False.elim (h (Set.mem_univ _))) h₁
  refine ⟨u,hu,?_⟩
  have hh : ⟪op a A t u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),op a A t v⟫_ℂ := by
    rw [op_apply,op_apply,inner_add_left,inner_add_right,hs]
    congr 1
    unfold Screen.corr
    exact a.sym_L _ _ _
  have hn : energy a A t (u-v) = trial a A t p v - trial a A t p u := by
    rw [energy_eq,map_sub,Submodule.coe_sub,inner_sub_left,inner_sub_right,
      inner_sub_right,hh,hv,Complex.sub_re,Complex.sub_re,Complex.sub_re,
      ← inner_conj_symm (u:UnitTorusL2) p,Complex.conj_re,trial_eq,trial_eq,hv]
    ring
  have hm : δ/t * ‖((u-v:UnitTorusDomain):UnitTorusL2)‖^2 ≤ ε*t :=
    (hg (u-v)).trans (hn.le.trans (sub_le_iff_le_add'.mpr hu'))
  rw [Submodule.coe_sub,norm_sub_rev] at hm
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact ((le_div_iff₀' (div_pos hd ht)).mpr hm).trans_eq (by field_simp; ring)

end Critical.Shield.Local
