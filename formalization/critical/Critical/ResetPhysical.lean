import Critical.ResetFixed
import Critical.ResetBridge

/-! No microscopic volume appears in the change of a fixed-reference
measurement. The coefficient from each free constant mode cancels
the identical normalizing factor of the physical mean. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : Contact (Space Ω) β} {t : ℝ}

theorem Solution.fixed_bound (h : Solution a i t y) (ha : Screen.Near y.a β) (z : Space Ω) :
    ‖y.fixedResponse z‖ ≤ 4/β := by
  have ht := y.positive
  have he : Real.exp (-y.S) ≤ 1/(y.S+1) := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr (Real.add_one_le_exp _)
  have hc : y.S ≤ 2*y.base := by
    rw [y.base_eq]
    have hu : 1/(y.S+1) ≤ 1-y.S/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_of_le_one_right ht.le h.short]
    linarith only [he,hu]
  rw [Contact.fixedResponse,norm_smul,Complex.norm_real,Real.norm_of_nonneg
    (inv_nonneg.mpr y.base_pos.le)]
  refine (mul_le_mul_of_nonneg_left ((y.fixedG z).le_opNorm _)
    (inv_nonneg.mpr y.base_pos.le)).trans ?_
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one,
    inv_mul_le_iff₀ y.base_pos,← mul_div_assoc]
  refine (y.fixed_spec ha q.short z).2.trans ?_
  rw [div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [hc]) y.pos.le


private theorem fixed_integrable (P : ProbabilityMeasure Ω) (y : Contact (Space Ω) β)
    (ha : Screen.Near y.a β) (hd : β ≤ 1) :
    Integrable (fun z => (⟪e₀,y.fixedG z e₀⟫_ℂ).re) (supply P) := by
  have hm := (innerSL ℂ e₀).measurable.comp
    ((y.fixed_measurable ha hd).apply_continuousLinearMap e₀)
  refine Integrable.re (.mono' (integrable_const (‖e₀‖*(y.S/(β/2)*‖e₀‖)))
    hm.aestronglyMeasurable (.of_forall fun z => ?_))
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (((y.fixedG z).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (y.fixed_spec ha hd z).2 (norm_nonneg _))) (norm_nonneg _))

theorem price_upper (P : ProbabilityMeasure Ω) (q : Plan β) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {a b : Course (Space Ω) m} {n n' i j t}
      {y z : Contact (Space Ω) β},
      Schedule W a n M → Schedule W b n' M → Same a b → j ≤ b.r.k →
      Solution a i t y → Solution b j t z → Screen.Near y.a β → Paid W b n' j →
      Chargeable (supply P) y.fixedResponse a.τ (4/β) β M →
      y.physicalMean (supply P) - z.physicalMean (supply P) ≤ Real.exp (-(β*M)/60) := by
  filter_upwards [aggregate P q (4/β)] with M h
  intro W m a b n n' i j t y z sa sb he hj hy hz hn hb hu
  obtain ⟨F,hF,hg,hp⟩ := h sb hj hb he.time hu
  have ha := hy.symbol.trans (he.symbol.trans hz.symbol.symm)
  have ht := neg_injective (hy.time.trans hz.time.symm)
  have hf (w) : (⟪e₀,y.fixedG w e₀⟫_ℂ).re - (⟪e₀,z.fixedG w e₀⟫_ℂ).re ≤
      y.base^2*F w := by
    refine (y.fixed_upper z hn q.short ha ht w).trans (mul_le_mul_of_nonneg_left
      (le_trans ?_ (hg w)) (sq_nonneg _))
    rw [hy.phase,hz.phase]
    refine sub_le_sub_left ?_ _
    rw [Energy,← he.start]
    exact sa.increasing y.fixedResponse i w
  have hb' : y.base = z.base := by rw [Contact.base,Contact.base,Contact.S,Contact.S,ht]
  have hi := fixed_integrable P y hn q.short
  have hj' := fixed_integrable P z (ha ▸ hn) q.short
  unfold Contact.physicalMean
  dsimp only
  rw [← hb',← sub_div,sub_sub_sub_cancel_right,← integral_sub hi hj',div_le_iff₀ (sq_pos_of_pos
    y.base_pos),mul_comm _ (y.base^2)]
  refine (integral_mono (hi.sub hj') (hF.const_mul _) hf).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hp (sq_nonneg _)

theorem fixed_compare (P : ProbabilityMeasure Ω) (q : Plan β) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {a b : Course (Space Ω) m} {n n' i j t}
      {y z : Contact (Space Ω) β},
      Schedule W a n M → Schedule W b n' M → Same a b → Same b a →
      i ≤ a.r.k → j ≤ b.r.k → Solution a i t y → Solution b j t z →
      Screen.Near y.a β → Paid W a n i → Paid W b n' j →
      Chargeable (supply P) y.fixedResponse a.τ (4/β) β M →
      Chargeable (supply P) z.fixedResponse b.τ (4/β) β M →
      |y.physicalMean (supply P) - z.physicalMean (supply P)| ≤ Real.exp (-(β*M)/60) := by
  filter_upwards [price_upper P q] with M h
  intro W m a b n n' i j t y z sa sb he hf hi hj hy hz hn ha hb hu hv
  exact abs_sub_le_iff.mpr ⟨h sa sb he hj hy hz hn hb hu,h sb sa hf hi hz hy (hy.symbol.trans (he.symbol.trans hz.symbol.symm) ▸ hn) ha hv⟩

end Critical.Shield.Reset
