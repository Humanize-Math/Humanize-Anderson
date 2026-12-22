import Critical.ClockQuarticTests

/-! The leading third-cumulant heat rule, including the factor from the massive zero mode. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)

variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}

open Return.Difference

variable {t : ℝ}


namespace Character
open Quadrature Shield.Method


open Shield.Alarm.Mass.Force





namespace Coefficient

def primary (G : KineticMatrix) (t : ℝ) (k : Grid 4) := 4*cutoff (arg G t k)+2

theorem primary_bound (hG : matrixCube G (1/8)) (ht : 0 < t) (k : Grid 4) :
    |primary G t k| ≤ 6 := by
  rw [primary,abs_le]
  constructor <;> linarith only [abs_le.mp (cutoff_bound (arg_nonneg hG ht k))]

theorem normalized (G : KineticMatrix) (k : Grid 4) (t : ℝ) :
    scaled (baseRaw G k) t = primary G t k := by
  have he (s : ℝ) : baseRaw G k (s*t) = 4*Real.exp (-s*arg G t k)+2 := by
    unfold baseRaw eRaw arg
    rw [show -((2-1)*(s*t*matrixForm G (periodicFrequency 1 k))) =
      -s*(t*matrixForm G (periodicFrequency 1 k)) by ring,mul_one]
  have hc : Continuous (fun s : ℝ => 4*Real.exp (-s*arg G t k)) := by fun_prop
  rw [scaled]
  simp only [he]
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      (intervalIntegrable_const),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul]
  rfl

theorem profile (hG : matrixCube G (1/8)) (hd : 0 ≤ d)
    (h : ∀ i l, |shift r j t i l| ≤ d) (hb : |B r j G t| ≤ d) (k : Grid 4) :
    |gauss G (radiusTime t) (1/2) k *
      (cubicProfile r j G t k - primary G (radiusTime t) k)| ≤ 1000*d := by
  have h₀ := third_change (D:=shift r j t) (E:=0) (a:=B r j G t) (b:=0) hG hd
    (fun i l => by simpa using h i l) (by rwa [sub_zero]) k t
  have he : scaled (Quadrature.raw G 0 0 k) (radiusTime t) = primary G (radiusTime t) k := by
    rw [scaled_raw,normalized]
    simp [axisValue,matrixForm]
  rwa [thirdTerm,thirdTerm,he,← mul_sub] at h₀

theorem integral_primary (q : Rule G t d) :
    Approx (wt G t) (fun k => gauss G t 1 k * primary G t k) (4*κ) (12000*d) := by
  have h := (q.integrated.scale 4).add (q.ordinary.scale 2)
  convert h using 1
  · ext k
    rw [leg_eq,primary]
    ring
  · ring
  · norm_num
    ring

theorem average_primary {Y : Grid 4 → ℝ} (q : Rule G t d)
    (h : 0 ≤ a) (hy : ∀ k, |gauss G t (1/2) k*(Y k-primary G t k)| ≤ a) :
    |wt G t*(∑' k,gauss G t 1 k*Y k) - 4*κ| ≤ 12000*d+5*a := by
  have he : ∀ k, |gauss G t 1 k*Y k-gauss G t 1 k*primary G t k| ≤
      a*gauss G t (1/2) k := by
    intro k
    rw [← mul_sub,Stable.split_gauss, mul_assoc,abs_mul,abs_of_pos (show 0 < gauss G t (1/2) k from Real.exp_pos _),mul_comm]
    exact mul_le_mul_of_nonneg_right (hy k) (Real.exp_pos _).le
  have hh := (integral_primary q).add (Backward.third_loss q h he)
  simp only [add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right,add_sub_assoc,add_zero] at hh
  exact hh.error

variable [IsProbabilityMeasure μ]

theorem J_estimate (h : Valid r j) (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1)))
    (ha : v.p.a.ω = matrixSymbol G) (hp : 0 < r.profile j t)
    (q : Rule G (radiusTime t) d) (hu : radiusTime t ≤ d)
    (h₀ : 0 ≤ a)
    (hy : ∀ k, |gauss G (radiusTime t) (1/2) k*(thirdRatio r j t k-primary G (radiusTime t) k)| ≤ a) :
    |J r j G t-16*κ| ≤ 50000*d+20*a := by
  rw [h.third_eq ht ha q.positive (div_pos hp q.positive)]
  let E := Real.exp (-radiusTime t)
  let S := wt G (radiusTime t)*(∑' k,gauss G (radiusTime t) 1 k * thirdRatio r j t k)
  have he : 0 < E := Real.exp_pos _
  have hx : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Mass.pos t).le)
  have hh : 1-E ≤ radiusTime t := by unfold E; linarith only [Real.add_one_le_exp (-radiusTime t)]
  have hs : |S - 4*κ| ≤ 12000*d+5*a := average_primary q h₀ hy
  change |4*E*S-16*κ| ≤ _
  rw [show 4*E*S-16*κ = 4*E*(S-4*κ)-16*(1-E)*κ by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by positivity : 0 < 4*E),abs_mul,abs_of_pos κ_pos,
    abs_of_nonneg (by linarith only [hx] : 0 ≤ 16*(1-E))]
  linarith only [hh,hs,mul_le_mul_of_nonneg_right hx (abs_nonneg (S-4*κ)),hu,
    mul_le_mul_of_nonneg_left κ_le (sub_nonneg.mpr hx),q.step]

end Coefficient
end Character
end Critical.TwoLoop.Physical
