import Critical.TangentQuarticPrice
import Critical.SpatialKernelPrices
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance slotQuarticThresholdFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance slotQuarticThresholdProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}




open Reset
variable {c Q : ℝ}

theorem narrow_peak (hC : 0 < C) (hc : 0 < c) (hb : 0 < b) (hγ : 0 < γ)
    (hγ' : γ ≤ c/2) (hd : 0 < d) (hQ : 0 < Q) (hM : 3 ≤ M) (hu : Q ≤ M)
    (h₁ : C*Real.exp (-(b*M)) ≤ d) (h₂ : C*Real.exp (-(c/2*Q)) ≤ d)
    (h₅ : ε ≤ d*Real.exp (-(γ*Q))) (hs : 0 < s) {Y : Edge → ℂ}
    (hY : ∀ p q, s^4*‖Y (p,q)‖ ≤ C*Real.exp (-(c*(dist p q/s))))
    (x u : UnitTorus) (hu' : dist u x ≤ s) (p q : UnitTorus)
    (he : d/s^4*Real.exp (b*(dist u p/s)-γ*(dist p q/s)) < ‖Y (p,q)‖) :
    Peak Y x s (M^2) ε := by
  rw [div_mul_eq_mul_div,div_lt_iff₀' (by positivity)] at he
  have ha := he.trans_le (hY p q)
  rw [← lt_div_iff₀ (Real.exp_pos _),mul_div_assoc,← Real.exp_sub] at ha
  have h₀ := mul_nonneg hb.le (div_nonneg (dist_nonneg : 0 ≤ dist u p) hs.le)
  have h₃ := mul_le_mul_of_nonneg_right hγ'
    (div_nonneg (dist_nonneg : 0 ≤ dist p q) hs.le)
  have h₄ := mul_nonneg hc.le (div_nonneg (dist_nonneg : 0 ≤ dist p q) hs.le)
  have hp : dist u p/s < M := by
    by_contra! h
    exact (not_lt_of_ge h₁) (ha.trans_le (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [h₃,h₄,mul_le_mul_of_nonneg_left h hb.le])) hC.le))
  have hq : dist p q/s < Q := by
    by_contra! h
    exact (not_lt_of_ge h₂) (ha.trans_le (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [h₀,h₃,mul_le_mul_of_nonneg_left h hc.le])) hC.le))
  have hp' : dist p x < M*s+s := by
    rw [dist_comm u p] at hp
    exact (dist_triangle p u x).trans_lt (add_lt_add_of_lt_of_le ((div_lt_iff₀ hs).mp hp) hu')
  have hh : M*s + M*s + s ≤ M^2*s := by
    have hx : M+M+1 ≤ M^2 := by nlinarith only [hM]
    linarith only [mul_le_mul_of_nonneg_right hx hs.le]
  refine ⟨(p,q),?_,?_,?_⟩
  · change dist p x < _
    linarith only [hp',hh,hu,mul_pos hQ hs,mul_le_mul_of_nonneg_right hu hs.le]
  · change dist q x < _
    have ht := dist_triangle q p x
    rw [dist_comm q p] at ht
    linarith only [hp',ht,(div_lt_iff₀ hs).mp hq,hh,mul_le_mul_of_nonneg_right hu hs.le]
  · exact h₅.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [h₀,mul_le_mul_of_nonneg_left hq.le hγ.le]))
      hd.le) he)

theorem narrow_threshold (hC : 0 < C) (hc : 0 < c) (hσ : 0 < σ)
    (hu : σ ≤ 1/100) (o : Optic (Space Ω) β) (ho : o.γ ≤ c*σ/4) :
    ∀ᶠ M : ℝ in atTop, ∀ {s : ℝ}, 0 < s → ∀ {Y : Edge → ℂ},
      (∀ p q, s^4*‖Y (p,q)‖ ≤ C*Real.exp (-(c*(dist p q/s)))) →
      ∀ x u : UnitTorus, dist u x ≤ s → ∀ p q : UnitTorus,
      (o.D*M^(-1/2+σ))/s^4*Real.exp (o.κ/6*(dist u p/s)-o.γ*(dist p q/s)) < ‖Y (p,q)‖ →
      Peak Y x s (M^2) (crossing M σ) := by
  have hb : 0 < o.κ/6 := by have := o.hk; positivity
  filter_upwards [poly_inv hb C 1,eventually_ge_atTop (3:ℝ),
    (tendsto_rpow_atTop hσ).eventually_ge_atTop C,
    Real.tendsto_log_atTop.eventually (eventually_poly zero_lt_one 1 (2/c))] with M h hm h' hq
  have hM : 1 < M := by linarith
  have hp := zero_lt_one.trans hM
  have hl := Real.log_pos hM
  let Q := 2/c*Real.log M
  have hQ : 0 < Q := by unfold Q; positivity
  have hu' : Q ≤ M := by simpa only [one_mul,Real.exp_log hp,pow_one] using hq
  have hδ : M^(-1:ℝ) ≤ M^(-1/2+σ) :=
    Real.rpow_le_rpow_of_exponent_le hM.le (by linarith)
  have hd : M^(-1/2+σ) ≤ o.D*M^(-1/2+σ) := le_mul_of_one_le_left (by positivity) o.hd
  have h₁ : C*Real.exp (-(o.κ/6*M)) ≤ o.D*M^(-1/2+σ) := by
    rw [neg_mul,pow_one,one_div,← Real.rpow_neg_one] at h
    exact h.trans (hδ.trans hd)
  have h₂ : C*Real.exp (-(c/2*Q)) ≤ o.D*M^(-1/2+σ) := by
    rw [show c/2*Q = Real.log M by unfold Q; field_simp; ring, Real.exp_neg,Real.exp_log hp,
      ←Real.rpow_neg_one]
    refine le_trans ?_ hd
    refine le_trans (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ M^(-1:ℝ))) ?_
    rw [←Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hM.le (by linarith)
  have h₅ : crossing M σ ≤ o.D*M^(-1/2+σ)*Real.exp (-(o.γ*Q)) := by
    have hu : M^(-(σ/2)) ≤ Real.exp (-(o.γ*Q)) := by
      rw [Real.rpow_def_of_pos hp,Real.exp_le_exp]
      have h₀ : (c*σ/4)*Q = Real.log M * (σ/2) := by unfold Q; field_simp; ring
      linarith only [h₀,mul_le_mul_of_nonneg_right ho hQ.le]
    refine le_trans ?_ (mul_le_mul hd hu (by positivity)
      (by have := o.hd; positivity))
    rw [←Real.rpow_add hp,crossing,show -1/2+σ+ -(σ/2) = -1/2+σ/2 by ring]
  intro s hs Y hY x u hxu p q he
  exact narrow_peak hC hc hb o.hγ (by nlinarith only [ho,hu,hc])
    ((Real.rpow_pos_of_pos hp _).trans_le hd) hQ hm hu' h₁ h₂ h₅ hs hY x u hxu p q he


end Critical.Shield.Spatial.Quartic
