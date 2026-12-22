import Critical.OriginJetTail
import FixedMass.InitialTruncation
import Critical.MeterScaleField

/-! Integrated cutoff tails of the differentiated microscopic field.
The estimate is uniform over all allowed physical strengths. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
open Outer Set Filter
open scoped ENNReal
local notation "μ" => (P : Measure Z)

private theorem paid_tail_two {f : Z → ℝ} (hf : Measurable f) (hn : ∀ z, 0 ≤ f z)
    {A : ℝ} (ha : 0 < A)
    (hb : ∀ x : ℝ, 0 < x → (μ) {ω | x < f ω} ≤ ENNReal.ofReal (A*Real.exp (-x))) :
    Paid P f A := by
  refine ⟨f,?_,?_,.of_forall fun z => (abs_of_nonneg (hn z)).le⟩
  all_goals
    have hi : IntegrableOn (fun x : ℝ => A*Real.exp (-x)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul A
    have hh : (∫⁻ ω, ENNReal.ofReal (f ω) ∂(μ)) ≤
        ∫⁻ x : ℝ in Ioi 0, ENNReal.ofReal (A*Real.exp (-x)) := by
      rw [lintegral_eq_lintegral_meas_lt (μ) (.of_forall hn) hf.aemeasurable]
      exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono (fun x hx => hb x hx))
  · exact ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (.of_forall hn)).mpr
      (hh.trans_lt hi.lintegral_lt_top)⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hn) hf.aestronglyMeasurable]
    refine (ENNReal.toReal_mono hi.lintegral_lt_top.ne hh).trans_eq ?_
    rw [← integral_eq_lintegral_of_nonneg_ae (f := fun x : ℝ => A*Real.exp (-x))
      (.of_forall fun x => mul_nonneg ha.le (Real.exp_pos _).le) hi.aestronglyMeasurable,
      integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Z))

private theorem tail_probability_two {L x : ℝ} (hL : 1 ≤ L) (hx : 1 ≤ x)
    (he : 16416 ≤ Real.exp L) :
    (2*Real.exp L)^4*(1026*Real.exp (-((32*Real.sqrt L*x)^2))) ≤
      Real.exp (-(1018*L))*Real.exp (-(x^2)) := by
  rw [mul_pow,← Real.exp_nat_mul,mul_pow,mul_pow (32:ℝ),
    Real.sq_sqrt (zero_le_one.trans hL)]
  have he' : (2:ℝ)^4*Real.exp ((4:ℕ)*L)*(1026*Real.exp (-(32^2*L*x^2))) =
      16416*(Real.exp (4*L)*Real.exp (-(32^2*L*x^2))) := by norm_num;ring
  rw [he']
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have hlx := mul_le_mul_of_nonneg_right hL (sq_nonneg x)
  have hlx' := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) hx)
    (zero_le_one.trans hL)
  linarith only [hlx,hlx']

theorem tail_second :
    ∃ D : ℝ, 0 < D ∧ ∀ {i : Cutoff}, 1 ≤ i.length → 16416 ≤ Real.exp i.length →
    i.ε * (2*(φ.radius+3)) < 1 → ∀ {g : ℝ}, 0 < g → g*Real.sqrt i.length ≤ 8 →
    Paid P (fun z => tailField φ W i g D z ^ 2) ((D/i.ε^2)^2*Real.exp (-(1018*i.length))) := by
  obtain ⟨K,hK,hlip⟩ := φ.exists_lipschitz_bound
  let C := physicalNoiseScale φ.radius φ.bound K
  have hb := (abs_nonneg (φ.φ 0)).trans (φ.bounded 0)
  have hC : 0 < C := physicalNoiseScale_pos φ.radius_nonneg hb hK
  let D := 66*C*32*8
  have hD : 0 < D := by unfold D;positivity
  refine ⟨D,hD,?_⟩
  intro i hL he hi g hg hg'
  let d := D/i.ε^2
  have hi' := i.positive
  have hd : 0 < d := by unfold d;positivity
  let Y := tailField φ W i g D
  have hm : Measurable Y := by
    have ha := (φ.measurable_sample W i.ε).norm.const_mul g
    exact Measurable.ite (measurableSet_le ha measurable_const) measurable_const ha
  have hn (z) : 0 ≤ Y z := by
    unfold Y tailField
    split <;> positivity
  have htail (x : ℝ) (hx : 0 < x) :
      (μ) {z | x < Y z ^ 2 / d^2} ≤ ENNReal.ofReal (Real.exp (-(1018*i.length))*Real.exp (-x)) := by
    let u := max 1 (Real.sqrt x)
    have hu : 1 ≤ u := le_max_left _ _
    have hl := Real.one_le_sqrt.mpr hL
    let ξ (x : UnitTorus) (z : Z) := (φ.sample W i.ε z x).re
    have hh := microscopicNoise_sup_tail hi' i.small.le φ.radius_nonneg hb hK hi W
      φ.smooth.continuous.measurable φ.support φ.bounded hlip ξ
      (fun z => Complex.continuous_re.comp (φ.sample W i.ε z).continuous)
      (fun x => by
        filter_upwards [φ.sample_ae W hi' x] with z hz
        simp [ξ,hz]) (32*Real.sqrt i.length*u) (by nlinarith only [hu,hl])
    have hn' : 0 ≤ u := zero_le_one.trans hu
    refine (measure_mono ?_).trans (hh.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro z hz
      have hy : Real.sqrt x*d < Y z := by
        have hh : x*d^2 < Y z^2 := (lt_div_iff₀ (sq_pos_of_pos hd)).mp hz
        exact lt_of_pow_lt_pow_left₀ 2 (hn z) (by rw [mul_pow,Real.sq_sqrt hx.le];exact hh)
      have hy' : u*d < g*‖φ.sample W i.ε z‖ := by
        unfold Y tailField at hy
        split at hy
        · exact ((not_lt_of_ge (mul_nonneg (Real.sqrt_nonneg _) hd.le)) hy).elim
        · rw [show u = max 1 (Real.sqrt x) from rfl,max_mul_of_nonneg _ _ hd.le,one_mul]
          exact max_lt (lt_of_not_ge ‹_›) hy
      classical
      by_contra hneg
      have hbd : ‖φ.sample W i.ε z‖ ≤ 66*(C/i.ε^2)*(32*Real.sqrt i.length*u) := by
        apply (ContinuousMap.norm_le _ (by positivity)).mpr
        intro x
        have hz' : φ.sample W i.ε z x = ((φ.sample W i.ε z x).re:ℂ) :=
          Complex.ext rfl (φ.sample_real W i.ε z x)
        rw [hz',Complex.norm_real,Real.norm_eq_abs]
        exact le_of_not_gt fun h => hneg ⟨x,h⟩
      apply not_lt_of_ge _ hy'
      refine (mul_le_mul_of_nonneg_left hbd hg.le).trans ?_
      calc
        _ = g*Real.sqrt i.length*(66*C*32*u/i.ε^2) := by ring
        _ ≤ 8*(66*C*32*u/i.ε^2) := mul_le_mul_of_nonneg_right hg' (by positivity)
        _ = u*d := by unfold d D;ring
    · rw [show 2/i.ε = 2*Real.exp i.length by
        rw [show Real.exp i.length = 1/i.ε from Real.exp_log (one_div_pos.mpr hi')]
        ring]
      exact (tail_probability_two hL hu he).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (Real.sqrt_le_iff.mp (le_max_right 1 (Real.sqrt x))).2)) (Real.exp_pos _).le)
  have h := (paid_tail_two (P := P) ((hm.pow_const 2).div_const (d^2))
    (fun z => div_nonneg (sq_nonneg _) (sq_nonneg _))
    (Real.exp_pos _) htail).mul (sq_nonneg d)
  simpa only [mul_div_cancel₀ _ (sq_pos_of_pos hd).ne'] using h

end Critical.Shield.Method.Vary.Gauge.Shot
