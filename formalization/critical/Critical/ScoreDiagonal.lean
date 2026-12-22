import Critical.ScoreDense
import Critical.AlarmIntensity
import FixedMass.RareCorrectionOrder

/-! A compact smooth source at the observation scale can be inserted
before a much earlier screened inverse. Its heat smoothing and the
normalized free diagonal have vanishing graph error. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000

variable {a : RealAxis.HeatSymbol} {s α : ℝ} {d : Kinetic}

private theorem scalar {x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    |s*correctionSymbol s x - 1| ≤ s*x := by
  have he := mul_le_mul_of_nonneg_right (cutoffGreenSymbol_le_time (τ := s) hx)
    (correctionSymbol_pos hs hx).le
  rw [cutoffGreenSymbol_mul_correctionSymbol hs hx,freeHeatSymbol,neg_mul] at he
  have hl := mul_le_mul_of_nonneg_left (correctionSymbol_le_inv_time hs hx) hs.le
  rw [mul_inv_cancel₀ hs.ne'] at hl
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith only [he,Real.add_one_le_exp (-(s*x))]

theorem corrected (a : RealAxis.HeatSymbol) (hs : 0 < s) (u : UnitTorusDomain) :
    ‖(s:ℂ) • Screen.corr a s u - (u:UnitTorusL2)‖ ≤ 2*s*‖bareDomainOperator 1 u‖ := by
  let c (k : Grid 4) : ℂ := ↑((s*correctionSymbol s (a.ω k)-1)/massiveFrequency 1 k)
  have hc : 0 ≤ 2*s := by positivity
  have hh (k) : ‖c k‖ ≤ 2*s := by
    have hu := massiveFrequency_pos zero_lt_one k
    unfold c
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hu,div_le_iff₀ hu]
    refine (scalar hs (a.pos k)).trans ?_
    have he : a.ω k ≤ 2 * massiveFrequency 1 k := by
      change a.ω k ≤ 2 * (1+frequency k)
      linarith only [a.upper k]
    rw [mul_comm (2:ℝ) s,mul_assoc]
    exact mul_le_mul_of_nonneg_left he hs.le
  let T := torusFourierMultiplier (L := 1) c hc hh
  have he : (s:ℂ) • Screen.corr a s u - (u:UnitTorusL2) = T (bareDomainOperator 1 u) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold T
    rw [map_sub,map_smul,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      Screen.corr_repr a hs,torusFourierMultiplier_repr,bareDomainOperator_repr,←mul_assoc (c k)]
    simp only [c,←Complex.ofReal_mul,div_mul_cancel₀ _ (massiveFrequency_pos zero_lt_one k).ne',
      Complex.ofReal_sub,Complex.ofReal_one,←mul_assoc,sub_mul,one_mul]
  rw [he]
  exact T.le_of_opNorm_le (torusFourierMultiplier_norm_le _ _ _) _

theorem smooth_domain {r : ℝ} (q : UnitTorusDomain) (ha : 0 ≤ α) (hr : 0 < r) :
    ∃ y : UnitTorusDomain, (y:UnitTorusL2) = terminalSmoothing α r ha hr q ∧
      ‖bareDomainOperator 1 y‖ ≤ ‖bareDomainOperator 1 q‖ := by
  let S := terminalSmoothing α r ha hr
  let y := Graph.ofSource (S (bareDomainOperator 1 q))
  refine ⟨y,?_,?_⟩
  · have hh := Graph.bare_ofSource (S (bareDomainOperator 1 q))
    change bareDomainOperator 1 y = S (bareDomainOperator 1 q) at hh
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
      (massiveFrequency_pos zero_lt_one k).ne')
    rw [← bareDomainOperator_repr,hh]
    unfold S
    rw [terminalSmoothing_repr,terminalSmoothing_repr,bareDomainOperator_repr,
      mul_left_comm]
  · unfold y
    rw [Graph.bare_ofSource]
    exact (S.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (show ‖S‖ ≤ 1 from torusFourierMultiplier_norm_le _ _ _))

theorem approximate (a : RealAxis.HeatSymbol) (d : Kinetic)
    (hk : ∀ u, ‖d.D u‖ ≤ 2 * ‖bareDomainOperator 1 u‖)
    (hs : 0 < s) (ha : 0 ≤ α) (q : UnitTorusDomain) :
    ∃ y : UnitTorusDomain, (y:UnitTorusL2) = terminalSmoothing α s ha hs q ∧
      ‖(s:ℂ) • diagonal a d s y - (q:UnitTorusL2)‖ ≤
        (4+α)*(s*‖bareDomainOperator 1 q‖) := by
  obtain ⟨y,hy,hb⟩ := smooth_domain q ha hs
  refine ⟨y,hy,?_⟩
  have he : ‖(s:ℂ) • d.D y‖ ≤ s*(2*‖bareDomainOperator 1 q‖) := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left ((hk y).trans
      (mul_le_mul_of_nonneg_left hb (by norm_num))) hs.le
  have hm := smooth_loss ha hs q
  rw [←hy] at hm
  rw [diagonal,smul_add,add_sub_assoc]
  refine (norm_add_le _ _).trans ?_
  linarith only [he,hm,corrected a hs y,
    norm_sub_le_norm_sub_add_norm_sub ((s:ℂ) • Screen.corr a s y) (y:UnitTorusL2)
      (q:UnitTorusL2),mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*s by positivity)]

end Critical.Shield.Alarm.Selection

