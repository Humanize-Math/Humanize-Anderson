import Critical.AlarmForceStationary
import Critical.AlarmForceCharges

/-! The two heat responses used in the Wick contraction have
continuous kernels representing the changing relative diagonal. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set ShortTest
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

local instance : (volume : Measure UnitTorus).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle (1:ℝ))))
    (fun _ => volume) (fun _ => Measure.measurePreserving_neg
      (volume : Measure (AddCircle (1:ℝ))))).map_eq
set_option maxHeartbeats 360000


namespace Force
variable (a : RealAxis.HeatSymbol) (x : ℝ)


def bare (p q : UnitTorus) := ⟪H x p,H x q⟫_ℂ

def joined (p q : UnitTorus) := ⟪H x p,connector a x (H x q)⟫_ℂ

theorem unit_connector : connector a x unitVector = (multiplier a x 0:ℂ) • unitVector := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [repr_connector,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hk : k = 0
  · rw [hk]
  · have he : (torusOperatorFourierBasis 1).repr unitVector k = 0 := by
      rw [← coeff_eq]
      exact (torusOperatorMode_orthonormal 1).inner_eq_zero hk
    rw [he,mul_zero,mul_zero]

theorem joined_conj (p q : UnitTorus) :
    conj (joined a x q p) = joined a x p q := by
  rw [joined,inner_conj_symm,connector_symm,joined]

theorem bare_conj (p q : UnitTorus) : conj (bare x q p) = bare x p q :=
  inner_conj_symm _ _

theorem H_shift (z p : UnitTorus) : torusTranslationIsometry z (H x p) = H x (z+p) :=
  physicalHeatVector_translate (eighth x) z p

theorem H_diagonal : T x (H x 0) = diagonal x := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [← coeff_eq,← coeff_eq,T,H,coeff_heat (eighth x),coeff_diagonal,diagonal,
    coeff_diagonal,← Complex.ofReal_mul,← Real.exp_add]
  ring_nf

theorem T_commute (u : UnitTorusL2) :
    T x (connector a x u) = connector a x (T x u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [T,torusFourierHeat_repr,repr_connector,repr_connector,torusFourierHeat_repr,mul_left_comm]

theorem diagonal_ae :
    ∀ᵐ p ∂(volume : Measure UnitTorus), ∀ q,
      bare x q (q-p) = diagonal x p ∧ joined a x q (q-p) = connector a x (diagonal x) p := by
  have he := h_ae x (H x 0)
  rw [H_diagonal] at he
  have hf := h_ae x (connector a x (H x 0))
  rw [T_commute,H_diagonal] at hf
  filter_upwards [he,hf] with p hp hq
  intro q
  rw [hp,hq,← (torusTranslationIsometry (q-p)).inner_map_map (H x p) (H x 0),
    ← (torusTranslationIsometry (q-p)).inner_map_map (H x p) (connector a x (H x 0)),
    ← shift_connector,H_shift,H_shift,sub_add_cancel,add_zero]
  exact ⟨rfl,rfl⟩

theorem wick_ae :
    ∀ᵐ p ∂(volume : Measure UnitTorus), ∀ q,
      (4:ℂ) * joined a x q (q-p) + 2 * (multiplier a x 0:ℂ) * bare x q (q-p) =
        changingSlot a x x p := by
  filter_upwards [diagonal_ae a x,
    Lp.coeFn_add ((4:ℂ) • connector a x (diagonal x)) (((2*multiplier a x 0:ℝ):ℂ) • diagonal x),
    Lp.coeFn_smul (4:ℂ) (connector a x (diagonal x)),
    Lp.coeFn_smul (((2*multiplier a x 0:ℝ):ℂ)) (diagonal x)] with p hp h₀ h₁ h₂
  intro q
  rw [(hp q).1,(hp q).2,changingSlot,h₀,Pi.add_apply,h₁,h₂,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]

end Force
end Critical.Shield.Alarm.Mass
