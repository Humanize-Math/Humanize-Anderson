import Critical.AverageInverse
import Critical.MaskOptimizerWeak

/-! Obtain the symmetric reference inverse directly from the
pre-insertion gap. The correction need not be isotropic. -/
noncomputable section
namespace Critical.LocalAverage
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Ω : Type*} [MeasurableSpace Ω] (b : Sample Ω) (ω : Ω)
  (a : RealAxis.HeatSymbol) {t δ : ℝ}

def ref (t : ℝ) : Readout.Hamiltonian :=
  b.A ω + (Screen.corr a t).toLinearMap.comp UnitTorusDomain.subtype

theorem corr_self (t : ℝ) : (Screen.corr a t).adjoint = Screen.corr a t := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  exact (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
    (fun z => Complex.conj_eq_iff_im.mpr (Screen.corr_real a t z))

theorem ref_symm (t : ℝ) (u v : UnitTorusDomain) :
    ⟪ref b ω a t u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),ref b ω a t v⟫_ℂ :=
  Shield.Local.op_symm a t (b.symmetric ω) u v

theorem ref_self {U : UnitTorusOperator} (h : IsDomainInverse (ref b ω a t) U) :
    U.adjoint = U := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  have he := ref_symm b ω a t ⟨_,h.inDomain u⟩ ⟨_,h.inDomain v⟩
  rw [h.apply_inverse,h.apply_inverse] at he
  exact he.symm

theorem reference (ht : 0 < t) (hd : 0 < δ)
    (hg : Screen.Lower a (Screen.form (b.A ω)) t δ) :
    ∃ U, IsDomainInverse (ref b ω a t) U ∧ U.adjoint = U ∧ ‖U‖ ≤ δ⁻¹*t := by
  have hh (u : UnitTorusDomain) :
      ‖(u:UnitTorusL2)‖^2 ≤ δ⁻¹*t * (⟪ref b ω a t u,(u:UnitTorusL2)⟫_ℂ).re := by
    change _ ≤ _ * (⟪b.A ω u + Screen.corr a t u,(u:UnitTorusL2)⟫_ℂ).re
    rw [inner_add_left,Complex.add_re]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hg u) (by positivity : 0 ≤ δ⁻¹*t))
    unfold Screen.mass
    field_simp
    ring
  obtain ⟨U,hU,hu⟩ := b.solve ω (Screen.corr a t) (by positivity : 0 < δ⁻¹*t) hh
  exact ⟨U,hU,ref_self b ω a hU,hu⟩

end Critical.LocalAverage
