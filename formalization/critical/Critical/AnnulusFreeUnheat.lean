import Critical.AnnulusFreePivot
import Critical.StayPrefix
import FixedMass.PhysicalKernelCellPairing
import FixedMass.PhysicalHeatKernelForm

noncomputable section
namespace Critical.Tangent.GreenSum
open PAM4D FixedMass MeasureTheory RealAxis Trajectory.FirstContact
open scoped ENNReal FixedMass InnerProductSpace
local instance annularGShortFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {s t x a : ℝ}

theorem scalar_short (ht : 0 < t) (hst : t ≤ s) (hu : s ≤ 1) (hx : 0 < x)
    (ha : 0 ≤ a) (hh : x ≤ 1+2*a) :
    Real.exp (-(t/16*a)) * (x + correctionSymbol s x) ≤ 64/t := by
  have hc := (correctionSymbol_le_inv_time (ht.trans_le hst) hx).trans (inv_anti₀ ht hst)
  have he : 1 ≤ Real.exp (t/16*a) := Real.one_le_exp_iff.mpr (by positivity)
  have he' := Real.add_one_le_exp (t/16*a)
  rw [Real.exp_neg,inv_mul_eq_div,div_le_div_iff₀ (Real.exp_pos _) ht]
  linarith only [mul_le_mul_of_nonneg_right hh ht.le,mul_le_mul_of_nonneg_right hc ht.le,
    inv_mul_cancel₀ ht.ne',he,he',hst,hu]

section Estimate
variable (d : HeatSymbol) (S : ℝ) (ht : 0 < t)
  (hst : t ≤ HeatSymbol.time S) (hu : HeatSymbol.time S ≤ 1)


private def extent (d : HeatSymbol) (S t : ℝ) (k : Grid 4) :=
  Real.exp (-(t/16*frequency k)) * (d.ω k + correctionSymbol (HeatSymbol.time S) (d.ω k))

include ht hst hu in
private theorem extent_bound (k : Grid 4) :
    ‖(extent d S t k : ℂ)‖ ≤ 64/t := by
  have hx := d.pos k
  have hc := correctionSymbol_pos (HeatSymbol.time_pos S) hx
  rw [Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ extent d S t k by unfold extent; positivity)]
  exact scalar_short ht hst hu hx (Finset.sum_nonneg fun _ _ => sq_nonneg _) (d.upper k)

include ht hst hu in
theorem heat_by_short (u : UnitTorusL2) :
    ‖torusFourierHeat (L:=1) (t/16) (by positivity) u‖ ≤ 64/t*‖d.shortGreen S u‖ := by
  let T := torusFourierMultiplier (L:=1) _ (by positivity : 0 ≤ 64/t) (extent_bound d S ht hst hu)
  have he : torusFourierHeat (L:=1) (t/16) (by positivity) u = T (d.shortGreen S u) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold T
    rw [torusFourierHeat_repr,torusFourierMultiplier_repr,HeatSymbol.shortGreen,
      torusFourierMultiplier_repr,← mul_assoc,← Complex.ofReal_mul,extent,
      mul_assoc,mul_comm (_ + _),cutoffGreenSymbol_mul_regularized (HeatSymbol.time_pos S) (d.pos k),
      mul_one,torusHeatSymbol,Complex.ofReal_exp,Complex.ofReal_neg]
    rfl
  rw [he]
  exact (T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (torusFourierMultiplier_norm_le _ _ _) (norm_nonneg _))


end Estimate

theorem real_heat (t : ℝ) (ht : 0 ≤ t) (u v : UnitTorusL2) :
    ⟪torusFourierHeat (L:=1) t ht u,v⟫_ℂ = ⟪u,torusFourierHeat t ht v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (torusFourierHeat _ _ u),← e.inner_map_map u,
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e (torusFourierHeat t ht u) k,e v k⟫_ℂ = ⟪e u k,e (torusFourierHeat t ht v) k⟫_ℂ
  simp only [e,torusFourierHeat_repr,← smul_eq_mul,inner_smul_right,inner_smul_left,
    torusHeatSymbol,← Complex.exp_conj,map_neg,Complex.conj_ofReal]

variable {Ω : Type*} [MeasurableSpace Ω] {β : ℝ}

def broad (y : Contact Ω β) {t : ℝ} (h : 2*t ≤ y.S) (a : UnitTorus) :=
  physicalHeatVector (L:=1) (show 0 < y.S/16 - t/16 by linarith only [y.positive,h]) a

variable (y : Contact Ω β) (z : Ω)

theorem heat_broad (ht : 0 < t) (h : 2*t ≤ y.S) (a : UnitTorus) :
    torusFourierHeat (L:=1) (t/16) (by positivity) (broad y h a) =
      physicalHeatVector (show 0 < y.S/16 by linarith only [y.positive]) a := by
  rw [broad,physicalHeatVector_add (show 0 < t/16 by positivity)]
  congr 1
  ring

def roomCost (β : ℝ) :=
  64*(16*exists_physicalHeatVector_norm_le_inverse.choose/β +
    16*exists_physicalHeatVector_norm_le_inverse.choose)

theorem later (ht : 0 < t) (h : 2*t ≤ y.S) (hu : y.S ≤ 1) (a : UnitTorus)
    (F : UnitTorusOperator)
    (hg : y.G z - y.a.shortGreen y.s = y.a.shortGreen y.s * F * y.a.shortGreen y.s) :
    let T := torusFourierHeat (L:=1) (t/16) (by positivity)
    ‖y.G z (T (broad y h a))‖ ≤ roomCost β ∧
      t*‖branch T (y.a.shortGreen y.s) F (broad y h a)‖ ≤ roomCost β := by
  intro T
  have ht' : t ≤ y.S := by linarith
  let c := exists_physicalHeatVector_norm_le_inverse.choose
  have hc : 0 ≤ c := exists_physicalHeatVector_norm_le_inverse.choose_spec.1
  have hy : 0 < y.S/16 := by linarith only [y.positive]
  have hw : ‖T (broad y h a)‖ ≤ (16*c) / y.S := by
    unfold T
    rw [heat_broad y ht]
    exact (exists_physicalHeatVector_norm_le_inverse.choose_spec.2 hy
      (by linarith only [hu]) a).trans_eq (by change c*(y.S/16)⁻¹ = _; ring)
  have hh (u : UnitTorusL2) : T (y.a.shortGreen y.s u) = y.a.shortGreen y.s (T u) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold T
    rw [torusFourierHeat_repr,HeatSymbol.shortGreen,torusFourierMultiplier_repr,
      torusFourierMultiplier_repr,torusFourierHeat_repr,mul_left_comm]
  have hv : ‖y.G z‖ ≤ y.S/β := (y.solve z).choose_spec.2
  refine ⟨(pulse_norm T (y.G z) _ y.positive y.pos hw hv).trans ?_,
    branch_bound T (y.G z) (y.a.shortGreen y.s) F _ y.positive ht y.pos hw hv
      (y.data z).short hh hg (heat_by_short y.a y.s ht ht' hu)⟩
  have hb : 0 ≤ 16*c/β := div_nonneg (by positivity) y.pos.le
  change _ ≤ 64*(16*c/β+16*c)
  linarith only [hb,hc]

end Critical.Tangent.GreenSum
