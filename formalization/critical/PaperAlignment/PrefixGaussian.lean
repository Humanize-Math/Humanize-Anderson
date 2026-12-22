import PaperAlignment.PrefixBand

/-! Gaussian tails from a moment estimate with distinct threshold and
random parts, above the precise threshold used by the covering argument. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Arc
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Function
open scoped FixedMass Topology InnerProductSpace ENNReal NNReal
local instance prefixGaussianFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F G : Z → ℝ} {a b d A B C D w s t : ℝ} {p : ℕ}

variable {N z c : ℝ}

theorem threshold_charge (hc : 0 < c) : ∀ᶠ N in atTop, ∀ {z : ℝ},
    roughThreshold 1 N 4 ≤ z → 1 ≤ c*N*z^2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/c))] with N hn hl z hz
  have hn' := zero_lt_one.trans_le hn
  have hh : roughThreshold 1 N 4 = (1+Real.log N)^4/Real.sqrt N := by
    unfold roughThreshold
    rw [show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg hn'.le,← Real.sqrt_eq_rpow]
    ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (threshold zero_lt_one hn).le hz 2) (by positivity))
  rw [hh,div_pow,Real.sq_sqrt hn'.le,← pow_mul,
    show c*N*((1+Real.log N)^(4*2)/N) = c*(1+Real.log N)^(4*2) by field_simp; ring]
  have hl' : 1 ≤ 1+Real.log N := le_add_of_nonneg_right (Real.log_nonneg hn)
  rw [mul_comm c,← div_le_iff₀ hc]
  exact (hl.trans (le_add_of_nonneg_left zero_le_one)).trans
    (le_self_pow₀ hl' (by norm_num))

theorem select_moment (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, 1 ≤ N ∧
      ∀ {z : ℝ}, roughThreshold 1 N 4 ≤ z → z ≤ 1 →
      ∃ p : ℕ, 0 < p ∧ c*N*z^2 ≤ p ∧
        budget N (roughThreshold 1 N 4/8) D p ≤ 3*z/8 := by
  let a := 1/(12*D+1)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := (div_le_one (by positivity : 0 < 12*D+1)).mpr (by linarith)
  have hD' : D*a ≤ 1/12 := by
    unfold a
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  let c := a^2/2
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),threshold_charge hc] with N hn hq
  refine ⟨hn,?_⟩
  intro z hz hu
  have hN := zero_lt_one.trans_le hn
  have hz' := (threshold zero_lt_one hn).trans_le hz
  let p := ⌈c*N*z^2⌉₊
  have hp : 0 < p := Nat.ceil_pos.mpr (by positivity)
  have hp' : c*N*z^2 ≤ p := Nat.le_ceil _
  have hn' := hq hz
  have hu' : (p:ℝ) < c*N*z^2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h₀ : (p:ℝ)/N ≤ (a*z)^2 := by
    rw [div_le_iff₀ hN]
    unfold c at *
    linarith only [hn',hu']
  have h₁ : Real.sqrt p/Real.sqrt N ≤ a*z := by
    rw [← Real.sqrt_div (by positivity)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,h₀⟩
  have h₂ : (1+(p:ℝ))/N ≤ 2*(a*z) := by
    have hh := h₀.trans (pow_le_of_le_one (by positivity)
      (mul_le_one₀ ha' hz'.le hu) (by norm_num))
    have h₃ := div_le_div_of_nonneg_right (hn'.trans hp') hN.le
    rw [add_div]
    linarith
  refine ⟨p,hp,hp',?_⟩
  unfold budget
  linarith only [hz,mul_le_mul_of_nonneg_left h₁ hD.le,mul_le_mul_of_nonneg_left h₂ hD.le,
    mul_le_mul_of_nonneg_right hD' hz'.le]

theorem Moment.geometric [IsFiniteMeasure μ] {x : ℝ}
    (hx : 0 < x) (h : Moment μ p F (x/2)) :
    μ.real {ω | x < F ω} ≤ Real.exp (-(Real.log 2*p)) := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (f := fun ω => |F ω|^p) (μ := μ) (.of_forall fun _ => by positivity) h.1 (x^p)
  refine (measureReal_mono (s₂ := {ω | x^p ≤ |F ω|^p}) ?_).trans ?_
  · intro ω hω
    exact pow_le_pow_left₀ hx.le ((le_of_lt (show x < F ω from hω)).trans (le_abs_self _)) _
  apply le_of_mul_le_mul_left _ (pow_pos hx p)
  refine hm.trans (h.2.trans_eq ?_)
  rw [mul_comm (Real.log 2),← mul_neg,Real.exp_nat_mul,Real.exp_neg,
    Real.exp_log (by norm_num),div_eq_mul_inv,mul_pow]

theorem band_points (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop,
      ∀ {w t : ℝ} (ht : 0 < t), 0 < w →
      ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
        {V : Z → UnitTorusOperator}, (∀ u, Measurable fun z => V z u) →
      Band μ ht w V N (roughThreshold 1 N 4/8) D → ∀ K,
      SmallPoints μ V ht w N (roughThreshold 1 N 4) 1 K c := by
  obtain ⟨c,hc,h⟩ := select_moment hD
  have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2*c,by positivity,?_⟩
  filter_upwards [h] with N hn w t ht hw Z _ μ _ V hm hb K z hz x y _
  obtain ⟨p,hp,hp',h₀⟩ := hn.2 hz.1 hz.2
  have hz' := (threshold zero_lt_one hn.1).trans_le hz.1
  let F (u : Z) := physicalRoughKernelEnvelope ht w (V u) x y
  let M := w^6*(1+dist x y/w)^16
  have hM : 0 < M := by unfold M; positivity
  have hF : Measurable F := (meas_kernel hm ht x y).norm.const_mul M
  have h1 := (hb p hp x y).dom hM.le hF (fun u => by
    change |M*‖physicalHeatSmoothedKernel ht (V u) (x,y)‖| ≤ _
    rw [abs_mul,abs_of_pos hM])
  rw [show M * (weight w x y * (budget N (roughThreshold 1 N 4/8) D p / w^6)) =
      budget N (roughThreshold 1 N 4/8) D p by
      unfold M weight physicalNonlinearWeight
      have hh : 0 < 1+dist x y/w := by positivity
      field_simp
      ac_rfl] at h1
  have h2 := h1.mono (budget_pos (zero_lt_one.trans_le hn.1)
    (by have := threshold zero_lt_one hn.1; positivity) hD p).le
    (h₀.trans_eq (by ring : 3*z/8 = 3*z/4/2))
  refine (h2.geometric (by positivity)).trans (Real.exp_le_exp.mpr ?_)
  rw [mul_assoc (Real.log 2) c N,mul_assoc (Real.log 2) _ (z^2)]
  exact neg_le_neg (mul_le_mul_of_nonneg_left hp' hh.le)

end Critical.Shield.Alarm.OffBall.Source.Arc
