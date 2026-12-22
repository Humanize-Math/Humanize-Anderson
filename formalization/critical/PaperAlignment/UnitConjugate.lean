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
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (U : UnitTorusL2 ≃ₗᵢ[ℂ] F)

/-- Conjugate the operator by the unitary change of coordinates, including
the normalization of the volume. -/
def conjugate (T : UnitTorusOperator) : F →L[ℂ] F :=
  U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem conjugate_apply (T : UnitTorusOperator) (f : UnitTorusL2) :
    conjugate U T (U f) = U (T f) := by
  change U (T (U.symm (U f))) = _
  rw [U.symm_apply_apply]

theorem conjugate_norm (T : UnitTorusOperator) : ‖conjugate U T‖ = ‖T‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
    intro z
    obtain ⟨f,rfl⟩ := U.surjective z
    rw [conjugate_apply,U.norm_map,U.norm_map]
    exact T.le_opNorm f
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
    intro f
    simpa only [conjugate_apply,U.norm_map] using (conjugate U T).le_opNorm (U f)

theorem conjugate_pair (X Y : UnitTorusOperator) (k f : UnitTorusL2) :
    ⟪U k,(conjugate U X - conjugate U Y) (U f)⟫_ℂ = ⟪k,(X-Y) f⟫_ℂ := by
  simp only [ContinuousLinearMap.sub_apply,conjugate_apply,← map_sub,U.inner_map_map]

theorem conjugate_amplitude (E W : UnitTorusOperator) (u f : UnitTorusL2) :
    Real.sqrt (‖conjugate U E (U u)‖^2 + t^2*(‖conjugate U E (U f)‖^2 +
      ‖conjugate U E (conjugate U W (U u))‖^2)) = amplitude E W t u f := by
  simp only [conjugate_apply,U.norm_map,amplitude]

include U in
theorem qave_in_units (p : ℕ) (C δ κ : ℝ) (hd : 0 < δ) (hk : 0 < κ) :
    ∀ᶠ n : ℝ in atTop, ∀ w : ℝ, Real.exp (-2*n) ≤ w → w ≤ 1 →
      ∀ r : ℝ, w^2 ≤ r → r ≤ 1 →
      ∀ {σ g h : ℝ}, Real.exp (-n) ≤ σ → 0 < g → g ≤ 1 → 0 < h → h ≤ 1 →
      h*g*δ⁻¹ ≤ 1/8 → h⁻¹ ≤ n^p → g⁻¹ ≤ n^p →
      ∀ (b : Sample Ω) (ω : Ω) (a : RealAxis.HeatSymbol)
        {P : UnitTorusOperator} {z : UnitTorus}, Cube.Restricts P z (C*n*w) →
        Screen.Lower a (Screen.form (b.A ω)) (w^2) δ →
        Decay.Error (ref b ω a (w^2)) (Decay.radial z w κ) (δ/2/w^2) →
        ∀ W, Dissipative W σ →
        h⁻¹*(∫ x in Set.Icc (0:ℝ) h, ‖conjugate U (localQ b ω P g (w^2) r W x)‖) ≤
          avgConstant δ * n^(49+p+p) * (1 + ‖conjugate U W‖ / σ) := by
  filter_upwards [averaged (Ω:=Ω) p C δ κ hd hk] with n hn
  intro w hw hw' r hl hr σ g h hσ hg hg' hh hh' hgδ hhp hgp b ω a P z hp hgap herr W hW
  simp_rw [conjugate_norm]
  exact hn w hw hw' r hl hr hσ hg hg' hh hh' hgδ hhp hgp b ω a hp hgap herr W hW

#print axioms qave_in_units
end Critical.Collar.Units
