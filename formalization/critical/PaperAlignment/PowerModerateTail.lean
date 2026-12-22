import Critical.SpatialRestartModerateFlags

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance evenTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance evenTailProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

def capEven (eP : ℕ) := (eP:ℝ)+10
theorem capEven_pos (eP : ℕ) : 0 < capEven eP := by unfold capEven; positivity
def pointBudget (eP : ℕ) := 10*(eP+10)
theorem pointBudget_cast (eP : ℕ) : (pointBudget eP:ℝ) = 10*capEven eP := by
  unfold pointBudget capEven
  push_cast
  rfl

namespace Moderate
variable (eP : ℕ) {c δ D ξ : ℝ}
theorem bar_ratio_even (hξ : 0 < ξ) (_hK : 0 < K) (hN : 1 < N) :
    bar K (4*capEven eP) N = Real.sqrt ((4*capEven eP)/ξ)*bar K ξ N := by
  have hc := capEven_pos eP
  have hl := Real.log_pos hN
  have hn := zero_lt_one.trans hN
  unfold bar
  rw [← Real.sqrt_mul (by positivity : 0 ≤ (4*capEven eP)/ξ)]
  congr 1
  field_simp
  ring

theorem tail_pay_even (_hc : 0 < c) (hK : 0 < K) (hK' : 4 ≤ c*K) (hξ : 0 < ξ)
    (hu : ξ ≤ (4*capEven eP)) (hN : 1 < N) (d : ℝ) (δ : ℝ) :
    2*Real.exp (-(c*(N*Real.exp (4*δ*d))*(bar K ξ N*Real.exp (-(2*δ*d)))^2)) +
      1/N^(pointBudget eP) ≤ 3*N^(-2*ξ : ℝ) := by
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
  have he' : 1/N^(pointBudget eP) ≤ N^(-2*ξ) := by
    rw [one_div,← Real.rpow_natCast,← Real.rpow_neg hp.le] 
    exact Real.rpow_le_rpow_of_exponent_le hN.le (by rw [pointBudget_cast]; linarith only [hu,capEven_pos eP])
  linarith only [hh,he']

variable [IsProbabilityMeasure μ]
def arrivalEven (A ξ : ℝ) := 3 * (Real.sqrt ((4*capEven eP)/ξ) + A)

theorem tail_charge_even (hA : 0 ≤ A) (hc : 0 < c) (hK : 0 < K) (hK' : 4 ≤ c*K)
    (hξ : 0 < ξ) (hu : ξ ≤ capEven eP) (hδ : 0 < δ)
    (hg : 4*δ ≤ γ) (hD : 4 ≤ γ*D) (hn : 4*δ ≤ 1) (hv : 128*δ*D ≤ 1) :
    ∀ᶠ N in atTop, ∀ {d : ℝ}, 0 ≤ d → ∀ {f : Z → ℝ}, Measurable f →
      (∀ z, f z ≤ A*Real.exp (-(γ*d))) →
      (d ≤ D*(1+Real.log N) →
        ∀ {u}, N^(-17/32:ℝ) ≤ u → u ≤ 1 →
        ∀ {R : ℝ}, 1 ≤ R → R ≤ N → R ≤ Real.exp d →
          μ.real {z | u < f z} ≤ 2*Real.exp (-(c*(N*R)*u^2)) + 1/N^(pointBudget eP)) →
      (∫ z, extra f (bar K ξ N*Real.exp (-(2*δ*d))) z ∂μ) ≤
        arrivalEven eP A ξ * bar K ξ N * N^(-2*ξ) * Real.exp (-(2*δ*d)) := by
  have hp₀ := capEven_pos eP
  have hcap : 10 ≤ capEven eP := le_add_of_nonneg_left (Nat.cast_nonneg _)
  filter_upwards [bar_window hK hξ hδ hn hv,bar_window hK (by positivity : (0:ℝ) < (4*capEven eP)) hδ hn hv,
    bar_scale hK hξ,far_pay (A:=A) hδ hg hD hK hξ,eventually_gt_atTop (1:ℝ)] with N h₁ h₂ h₃ h₄ hN
  have hp := zero_lt_one.trans hN
  have ha := bar_pos hK hξ hN
  have hβ : 0 < bar K (4*capEven eP) N := bar_pos hK (by positivity) hN
  intro d hd f hf hm htail
  by_cases hd' : d ≤ D*(1+Real.log N)
  · obtain ⟨hl,hh,hr,hr',hr''⟩ := h₁ hd hd'
    obtain ⟨hl',hh',_⟩ := h₂ hd hd'
    have h₅ := (htail hd' hl hh hr hr' hr'').trans
      (tail_pay_even eP hc hK hK' hξ (by linarith) hN d δ)
    have h₆ := (htail hd' hl' hh' hr hr' hr'').trans
      (tail_pay_even eP hc hK hK' (by positivity : (0:ℝ)<(4*capEven eP)) le_rfl hN d δ)
    have h₇ : Real.exp (-(γ*d)) ≤ Real.exp (-(2*δ*d)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hd))
    have h₈ : N^(-2*((4*capEven eP):ℝ)) ≤ bar K ξ N*N^(-2*ξ) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h₃.1 (by positivity))
      rw [← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hN.le (by linarith)
    refine (two_thresholds (μ:=μ) (a:=bar K ξ N*Real.exp (-(2*δ*d)))
      (b:=bar K (4*capEven eP) N*Real.exp (-(2*δ*d))) hf hm (by positivity)
      (by positivity) (by positivity)).trans ?_
    have h₉ := h₆.trans (mul_le_mul_of_nonneg_left h₈ (by positivity : (0:ℝ) ≤ 3))
    refine (add_le_add (mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤
        bar K (4*capEven eP) N*Real.exp (-(2*δ*d)))) (mul_le_mul
        (mul_le_mul_of_nonneg_left h₇ hA) h₉ measureReal_nonneg (by positivity))).trans_eq ?_
    rw [bar_ratio_even eP hξ hK hN]
    unfold arrivalEven
    ring
  · have hh (z : Z) : extra f (bar K ξ N * Real.exp (-(2*δ*d))) z = 0 :=
      max_eq_right (sub_nonpos.mpr ((hm z).trans (h₄ (lt_of_not_ge hd'))))
    simp_rw [hh,integral_zero]
    unfold arrivalEven
    positivity

end Moderate
end Critical.Shield.Spatial.Quartic


