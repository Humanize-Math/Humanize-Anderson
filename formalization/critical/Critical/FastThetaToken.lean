import Critical.FastThetaBlock

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastThetaTokenOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y h A B : ℝ} {a L : Coordinates.Kinetic}

/-- The empty token leaves the scalar diagram unchanged. A supplied
matrix differentiates a single heat line in that direction at identity. -/
abbrev Token := Option Coordinates.Kinetic

def term : Token → ℝ → I → ℝ
  | none, t, k => freeHeatSymbol t (massiveFrequency 1 k)
  | some L, t, k => -angle t L k

def target : Token → ℝ
  | none => continuum
  | some L => -(trMark L/2*continuum)

def cost : Token → ℝ
  | none => traceCost
  | some L => spreadCost*‖L‖

variable (J : Token)

theorem term_cont (k : I) : Continuous (fun t => term J t k) := by
  cases J <;> simp only [term,angle,freeHeatSymbol] <;> fun_prop

theorem cost_nonneg : 0 ≤ cost J := by
  cases J
  · exact traceCost_positive.le
  exact mul_nonneg spreadCost_pos.le (norm_nonneg _)

theorem term_rate (ht : 0 < t) (hu : t ≤ 1/4) :
    |t^2*(∑' k, term J t k) - target J| ≤ cost J*Real.sqrt t := by
  cases J with
  | none =>
    have h₁ : t ≤ 1 := hu.trans (by norm_num)
    exact (trace_rate ht h₁).trans (mul_le_mul_of_nonneg_left
      ((Real.le_sqrt ht.le ht.le).mpr (pow_le_of_le_one ht.le h₁ (by decide)))
        traceCost_positive.le)
  | some L =>
    simp only [term,target,cost,tsum_neg,mul_neg,neg_sub_neg,abs_sub_comm (_/2*continuum)]
    exact (angle_rate ht hu L).trans_eq (by ring)

theorem uniform_term (hs : 0 < s) (ht : 0 < t) :
    ∃ U : I → ℝ, Summable U ∧ (∀ k, 0 ≤ U k) ∧
      ∀ k u, u ∈ Icc s t → ‖term J u k‖ ≤ U k := by
  have hh (k : I) (u : ℝ) (hu : u ∈ Icc s t) :
      ‖freeHeatSymbol u (massiveFrequency 1 k)‖ ≤ freeHeatSymbol s (massiveFrequency 1 k) := by
    unfold freeHeatSymbol
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hu.1)
      (massiveFrequency_pos zero_lt_one k).le)
  cases J with
  | none => exact ⟨_,heat_sum hs 1,fun _ => (Real.exp_pos _).le,hh⟩
  | some L =>
    have hh' := (angle_sum hs L).summable.norm.mul_left (t/s)
    refine ⟨_,hh',fun k => mul_nonneg (by positivity) (norm_nonneg _),fun k u hu => ?_⟩
    have hu' := hs.trans_le hu.1
    simp only [term,norm_neg,angle,norm_mul,Real.norm_of_nonneg hu'.le,
      Real.norm_of_nonneg hs.le]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _))
      (hh k u hu) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [Real.norm_of_nonneg (show 0 ≤ freeHeatSymbol s (massiveFrequency 1 k) from (Real.exp_pos _).le)]
    field_simp
    ring

end Critical.LinearFlow.Meter.Trace
