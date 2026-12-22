import Critical.SpatialRestartModerateBar
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance moduleTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance moduleTailProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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
variable {c δ D ξ : ℝ} [IsProbabilityMeasure μ]

def extra (f : Z → ℝ) (u : ℝ) (z : Z) := max (f z-u) 0

theorem two_thresholds {a b d : ℝ} {f : Z → ℝ} (hf : Measurable f)
    (hu : ∀ z, f z ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    (∫ z, extra f a z ∂μ) ≤ b*μ.real {z | a < f z} + d*μ.real {z | b < f z} := by
  let U := {z | a < f z}
  let V := {z | b < f z}
  have hm : MeasurableSet U := measurableSet_lt measurable_const hf
  have hn : MeasurableSet V := measurableSet_lt measurable_const hf
  have hm' : Measurable (extra f a) := (hf.sub_const _).max measurable_const
  have hi : Integrable (extra f a) μ := by
    refine (integrable_const d).mono' hm'.aestronglyMeasurable (.of_forall fun z => ?_)
    unfold extra
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ ha).trans (hu z)) hd
  have hU := (integrable_const (μ:=μ) b).indicator hm
  have hV := (integrable_const (μ:=μ) d).indicator hn
  refine (integral_mono hi (hU.add hV) ?_).trans_eq ?_
  · intro z
    rw [Pi.add_apply,indicator,indicator]
    by_cases hz : b < f z
    · rw [if_pos (show z ∈ V from hz)]
      exact (max_le ((sub_le_self _ ha).trans (hu z)) hd).trans
        (le_add_of_nonneg_left (by split <;> simp [hb]))
    rw [if_neg (show z ∉ V from hz),add_zero]
    by_cases hz' : a < f z
    · rw [if_pos (show z ∈ U from hz')]
      exact max_le ((sub_le_self _ ha).trans (le_of_not_gt hz)) hb
    rw [if_neg (show z ∉ U from hz')]
    exact max_le (sub_nonpos.mpr (le_of_not_gt hz')) le_rfl
  · rw [integral_add' hU hV,integral_indicator hm,integral_indicator hn,setIntegral_const,
      setIntegral_const,smul_eq_mul,smul_eq_mul]
    simp only [U,V,mul_comm]

def arrival (A ξ : ℝ) := 3 * (Real.sqrt (40/ξ) + A)

theorem tail_charge (hA : 0 ≤ A) (hc : 0 < c) (hK : 0 < K) (hK' : 4 ≤ c*K)
    (hξ : 0 < ξ) (hu : ξ ≤ 10) (hδ : 0 < δ)
    (hg : 4*δ ≤ γ) (hD : 4 ≤ γ*D) (hn : 4*δ ≤ 1) (hv : 128*δ*D ≤ 1) :
    ∀ᶠ N in atTop, ∀ {d : ℝ}, 0 ≤ d → ∀ {f : Z → ℝ}, Measurable f →
      (∀ z, f z ≤ A*Real.exp (-(γ*d))) →
      (d ≤ D*(1+Real.log N) →
        ∀ {u}, N^(-17/32:ℝ) ≤ u → u ≤ 1 →
        ∀ {R : ℝ}, 1 ≤ R → R ≤ N → R ≤ Real.exp d →
          μ.real {z | u < f z} ≤ 2*Real.exp (-(c*(N*R)*u^2)) + 1/N^100) →
      (∫ z, extra f (bar K ξ N*Real.exp (-(2*δ*d))) z ∂μ) ≤
        arrival A ξ * bar K ξ N * N^(-2*ξ) * Real.exp (-(2*δ*d)) := by
  filter_upwards [bar_window hK hξ hδ hn hv,bar_window hK (by norm_num : (0:ℝ) < 40) hδ hn hv,
    bar_scale hK hξ,far_pay (A:=A) hδ hg hD hK hξ,eventually_gt_atTop (1:ℝ)] with N h₁ h₂ h₃ h₄ hN
  have hp := zero_lt_one.trans hN
  have ha := bar_pos hK hξ hN
  have hβ : 0 < bar K 40 N := bar_pos hK (by norm_num) hN
  intro d hd f hf hm htail
  by_cases hd' : d ≤ D*(1+Real.log N)
  · obtain ⟨hl,hh,hr,hr',hr''⟩ := h₁ hd hd'
    obtain ⟨hl',hh',_⟩ := h₂ hd hd'
    have h₅ := (htail hd' hl hh hr hr' hr'').trans
      (tail_pay hc hK hK' hξ (by linarith) hN d δ)
    have h₆ := (htail hd' hl' hh' hr hr' hr'').trans
      (tail_pay hc hK hK' (by norm_num : (0:ℝ)<40) le_rfl hN d δ)
    have h₇ : Real.exp (-(γ*d)) ≤ Real.exp (-(2*δ*d)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hd))
    have h₈ : N^(-2*(40:ℝ)) ≤ bar K ξ N*N^(-2*ξ) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h₃.1 (by positivity))
      rw [← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hN.le (by linarith)
    refine (two_thresholds (μ:=μ) (a:=bar K ξ N*Real.exp (-(2*δ*d)))
      (b:=bar K 40 N*Real.exp (-(2*δ*d))) hf hm (by positivity)
      (by positivity) (by positivity)).trans ?_
    have h₉ := h₆.trans (mul_le_mul_of_nonneg_left h₈ (by norm_num : (0:ℝ) ≤ 3))
    refine (add_le_add (mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤
        bar K 40 N*Real.exp (-(2*δ*d)))) (mul_le_mul
        (mul_le_mul_of_nonneg_left h₇ hA) h₉ measureReal_nonneg (by positivity))).trans_eq ?_
    rw [bar_ratio hξ hK hN]
    unfold arrival
    ring
  · have hh (z : Z) : extra f (bar K ξ N * Real.exp (-(2*δ*d))) z = 0 :=
      max_eq_right (sub_nonpos.mpr ((hm z).trans (h₄ (lt_of_not_ge hd'))))
    simp_rw [hh,integral_zero]
    unfold arrival
    positivity

end Moderate
end Critical.Shield.Spatial.Quartic
