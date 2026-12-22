import Critical.JointMeanEstimate

/-! Absorb the logarithmic weights uniformly above the rough threshold. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance moderateMeanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000


namespace Point

private theorem moderate_scale {N : ℝ} (hN : 0 < N) (A B : ℝ) :
    (A*Real.log N)^16*(B*((2*Real.pi)/Real.sqrt N)^(567/512:ℝ)) =
    (A^16*B*(2*Real.pi)^(567/512:ℝ) * ((Real.log N)^16/N^(23/1024:ℝ))) *
      N^(-17/32:ℝ) := by
  have he : N^(-17/32:ℝ) / N^(23/1024:ℝ) =
      1 / (Real.sqrt N)^(567/512:ℝ) := by
    rw [← Real.rpow_sub hN,one_div,Real.sqrt_eq_rpow,← Real.rpow_mul hN.le,
      ← Real.rpow_neg hN.le]
    norm_num
  rw [Real.div_rpow (by positivity) (Real.sqrt_nonneg _),mul_pow]
  calc
    _ = A^16*B*(2*Real.pi)^(567/512:ℝ) * (Real.log N)^16 *
        (1 / (Real.sqrt N)^(567/512:ℝ)) := by ring
    _ = _ := by rw [← he]; ring

theorem moderate_weight {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∀ᶠ N in atTop, ∀ {g d : ℝ}, 0 ≤ g → g ≤ (2*Real.pi)/Real.sqrt N →
      0 ≤ d → d ≤ D*(1+Real.log N) →
      (1+d)^16 * (B*g^(567/512:ℝ)) ≤ N^(-17/32:ℝ)/4 := by
  let E := 1+2*D
  let K := E^16*B*(2*Real.pi)^(567/512:ℝ)
  have h : Tendsto (fun N => K*((Real.log N)^16/N^(23/1024:ℝ))) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,mul_zero] using
      ((isLittleO_log_rpow_rpow_atTop ((16:ℕ):ℝ)
        (by norm_num : (0:ℝ) < 23/1024)).tendsto_div_nhds_zero.const_mul K)
  filter_upwards [h.eventually_le_const (by positivity : 0 < (1:ℝ)/4),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (1:ℝ)] with N hN hn hl
  intro g d hg h₁ hd hs
  have hp := zero_lt_one.trans_le hl
  have he : 1 + d ≤ E*Real.log N := by
    unfold E
    linarith only [hn,hs,mul_le_mul_of_nonneg_left hn hD]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) he 16)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hg h₁ (by norm_num)) hB)
    (by positivity) (by positivity)).trans ?_
  rw [moderate_scale hp]
  exact (mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hp.le (-17/32))).trans
    (by linarith)

end Point
end Critical.Shield.Alarm

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance moderateAverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set

open OffBall Force

theorem moderate_average (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (hm : MovingProbes m) {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    ∀ {j}, j ≤ a.r.k → ∀ {x}, x ∈ a.r.arc j → FirstAt a P j x →
    ∀ u v : UnitTorus, dist u v / Real.exp x ≤ D*(1+Real.log N) →
    |∫ ω, Point.eval (peeling x) (Real.exp x) u v (courseField a j x ω) ∂(supply P)| ≤ N^(-17/32:ℝ)/4 := by
  obtain ⟨C,b,hC,hb,hk⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/32) (by norm_num)
  obtain ⟨A,hA,hE⟩ := edges hb
  obtain ⟨H,hH,h⟩ := Point.mean_bound (μ := supply P)
  filter_upwards [hk,Point.moderate_weight (by positivity : 0 ≤ H*(1+C*A)) hD] with N hn hd
  intro a ha he j hj x hx ho u v hsep
  subst N
  obtain ⟨hu,_,hk⟩ := hn rfl he hj hx
  obtain ⟨hv,hs⟩ := he.control_stationary hm hj hx
  have hg : coupling a.i.strength a.i.ε = a.i.strength/Real.sqrt a.i.length := rfl
  have h₀ : 0 ≤ coupling a.i.strength a.i.ε :=
    div_nonneg a.i.coupling_pos.le (Real.sqrt_nonneg _)
  have h₁ : coupling a.i.strength a.i.ε ≤ (2*Real.pi)/Real.sqrt a.i.length := by
    rw [hg]
    exact div_le_div_of_nonneg_right he.strength (Real.sqrt_nonneg _)
  have h₂ := hk (half_pos (peeling x)) (by unfold radiusTime; ring)
  refine le_trans ?_ (hd h₀ h₁ (by positivity) hsep)
  exact h hu h₀ hC hA hE hv hs h₂ ho u v

end PointCut
end Critical.Shield.Method
