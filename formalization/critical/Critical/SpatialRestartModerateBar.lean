import Critical.SpatialRestartModerateSpec
import Critical.SpatialRestartModeratePoints
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance moduleBarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance moduleBarProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000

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




open Reset Method.MeanPath Deep


open scoped ENNReal
local notation "V₂" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

namespace Moderate
variable {c δ D ξ : ℝ}

def bar (K ξ N : ℝ) := Real.sqrt (K*ξ*Real.log N/N)

theorem bar_pos (hK : 0 < K) (hξ : 0 < ξ) (hN : 1 < N) : 0 < bar K ξ N := by
  have := Real.log_pos hN
  have hn := zero_lt_one.trans hN
  unfold bar
  positivity

theorem bar_scale (hK : 0 < K) (hξ : 0 < ξ) :
    ∀ᶠ N in atTop, N^(-1/2:ℝ) ≤ bar K ξ N ∧ bar K ξ N ≤ 1 := by
  have ht := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (K*ξ))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const zero_lt_one,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/(K*ξ))),
    eventually_gt_atTop (1:ℝ)] with N hu hb hN
  have hn := zero_lt_one.trans hN
  have hl := Real.log_pos hN
  have hθ : 1 ≤ K*ξ*Real.log N := (div_le_iff₀' (by positivity)).mp hb
  unfold bar
  constructor
  · rw [show (-1/2:ℝ) = -(1/2) by ring,show N^(-(1/2):ℝ) = Real.sqrt N⁻¹ by rw [Real.sqrt_eq_rpow,Real.inv_rpow hn.le,Real.rpow_neg hn.le]]
    exact Real.sqrt_le_sqrt (by rw [← one_div]; exact div_le_div_of_nonneg_right hθ hn.le)
  · refine Real.sqrt_le_iff.mpr ⟨zero_le_one,?_⟩
    rw [one_pow,mul_div_assoc]
    exact hu

theorem bar_ratio (hξ : 0 < ξ) (_hK : 0 < K) (hN : 1 < N) :
    bar K 40 N = Real.sqrt (40/ξ)*bar K ξ N := by
  have hl := Real.log_pos hN
  have hn := zero_lt_one.trans hN
  unfold bar
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 40/ξ)]
  congr 1
  field_simp
  ring

theorem bar_window (hK : 0 < K) (hξ : 0 < ξ) (hδ : 0 < δ)
    (hu : 4*δ ≤ 1) (hv : 128*δ*D ≤ 1) :
    ∀ᶠ N in atTop, ∀ {d : ℝ}, 0 ≤ d → d ≤ D*(1+Real.log N) →
      let z := bar K ξ N * Real.exp (-(2*δ*d))
      let R := Real.exp (4*δ*d)
      N^(-17/32:ℝ) ≤ z ∧ z ≤ 1 ∧ 1 ≤ R ∧ R ≤ N ∧ R ≤ Real.exp d := by
  filter_upwards [bar_scale hK hξ,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with N h hn hl
  have hp := zero_lt_one.trans hn
  have h₁ := Real.log_pos hn
  intro d hd hu' z R
  have hh : 128*δ*d ≤ 2*Real.log N := by
    refine (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 128*δ)).trans ?_
    rw [← mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 1+Real.log N),hl]
  refine ⟨?_,?_,Real.one_le_exp_iff.mpr (by positivity),?_,
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hu hd])⟩
  · have hb : N^(-1/32:ℝ) ≤ Real.exp (-(2*δ*d)) := by
      rw [Real.rpow_def_of_pos hp,Real.exp_le_exp]
      linarith only [hh,h₁]
    refine le_trans (le_of_eq ?_) (mul_le_mul h.1 hb (by positivity) (Real.sqrt_nonneg _))
    rw [← Real.rpow_add hp]
    norm_num
  · exact (mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans h.2
  · exact (Real.exp_le_exp.mpr (by linarith only [hh,h₁] : 4*δ*d ≤ Real.log N)).trans_eq (Real.exp_log hp)

theorem tail_pay (_hc : 0 < c) (hK : 0 < K) (hK' : 4 ≤ c*K) (hξ : 0 < ξ)
    (hu : ξ ≤ 40) (hN : 1 < N) (d : ℝ) (δ : ℝ) :
    2*Real.exp (-(c*(N*Real.exp (4*δ*d))*(bar K ξ N*Real.exp (-(2*δ*d)))^2)) +
      1/N^100 ≤ 3*N^(-2*ξ : ℝ) := by
  have hp := zero_lt_one.trans hN
  have h₁ := Real.log_pos hN
  have hr : Real.exp (4*δ*d)*Real.exp (-(2*δ*d))^2 = 1 := by
    rw [sq,← Real.exp_add,← Real.exp_add,show 4*δ*d + (-(2*δ*d) + -(2*δ*d)) = 0 by ring,
      Real.exp_zero]
  have he : c*(N*Real.exp (4*δ*d))*(bar K ξ N*Real.exp (-(2*δ*d)))^2 =
      c*K*(ξ*Real.log N) := by
    unfold bar
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    calc
      _ = c*K*(ξ*Real.log N)*(Real.exp (4*δ*d)*Real.exp (-(2*δ*d))^2) := by field_simp;ring
      _ = _ := by rw [hr,mul_one]
  rw [he]
  have hh : Real.exp (-(c*K*(ξ*Real.log N))) ≤ N^(-2*ξ) := by
    rw [Real.rpow_def_of_pos hp,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ c*K by linarith) (by positivity : 0 ≤ ξ*Real.log N)]
  have he' : 1/N^100 ≤ N^(-2*ξ) := by
    rw [one_div,← Real.rpow_natCast,← Real.rpow_neg hp.le] 
    exact Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num; linarith)
  linarith only [hh,he']

theorem far_pay (hδ : 0 < δ) (hg : 4*δ ≤ γ) (hD : 4 ≤ γ*D)
    (hK : 0 < K) (hξ : 0 < ξ) :
    ∀ᶠ N in atTop, ∀ {d : ℝ}, D*(1+Real.log N) < d →
      A*Real.exp (-(γ*d)) ≤ bar K ξ N * Real.exp (-(2*δ*d)) := by
  filter_upwards [bar_scale hK hξ,eventually_gt_atTop (1:ℝ),eventually_ge_atTop A] with N h hn hA
  have hp := zero_lt_one.trans hn
  have hl := Real.log_pos hn
  intro d hd
  have hg' : 0 < γ := by linarith
  have hd' : 0 < D := pos_of_mul_pos_right (show 0 < γ*D by linarith) hg'.le
  have hd₀ := lt_trans (by positivity : 0 < D*(1+Real.log N)) hd
  have h₁ := mul_le_mul_of_nonneg_right hg hd₀.le
  have h₂ : 4*(1+Real.log N) ≤ γ*d :=
    (mul_le_mul_of_nonneg_right hD (by positivity)).trans (by rw [mul_assoc]; gcongr)
  refine (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right h.1 (Real.exp_pos _).le))
  conv_lhs => lhs;rw [← Real.exp_log hp]
  rw [Real.rpow_def_of_pos hp,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [h₁,h₂,hl]

end Moderate
end Critical.Shield.Spatial.Quartic
