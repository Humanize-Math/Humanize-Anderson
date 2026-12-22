import Critical.FastThetaScale

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastThetaSlopeOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y h A B : ℝ} {a L : Coordinates.Kinetic}

def momentCost := 3*traceCost + 16*continuum

theorem momentCost_pos : 0 < momentCost := by
  have := continuum_pos
  have := traceCost_positive
  unfold momentCost
  positivity

theorem radical_rate (ht : 0 < t) (hu : t ≤ 1/4) :
    |t^2*radicalSum t - 2*continuum| ≤ momentCost*Real.sqrt t := by
  let h := Real.sqrt t
  have hp : 0 < h := Real.sqrt_pos.mpr ht
  have h₀ : |h| ≤ 1/2 := by
    rw [abs_of_pos hp]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,hu.trans_eq (by norm_num)⟩
  have h₁ : |-h| ≤ 1/2 := by rwa [abs_neg]
  have he := (abs_le.mp (trace_rate ht (hu.trans (by norm_num)))).1
  have hl := (abs_le.mp (scale_rate ht hu h₀)).2
  have hr := (abs_le.mp (scale_rate ht hu h₁)).2
  have hl' := mul_le_mul_of_nonneg_left (tangency ht h₀) (sq_nonneg t)
  have hr' := mul_le_mul_of_nonneg_left (tangency ht h₁) (sq_nonneg t)
  change |t^2*radicalSum t - 2*continuum| ≤ momentCost*h
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hp
  all_goals
    unfold momentCost
    have hh : h^2 = t := Real.sq_sqrt ht.le
    linarith only [he,hl,hr,hl',hr',congrArg (fun x => traceCost*x) hh,
      congrArg (fun x => continuum*x) hh]

def radial (t : ℝ) (k : I) := t * frequency k * freeHeatSymbol t (massiveFrequency 1 k)
def radialSum (t : ℝ) := ∑' k : I, radial t k

theorem radial_diff (t : ℝ) (k : I) :
    radial t k = radical t k - t*freeHeatSymbol t (massiveFrequency 1 k) := by
  rw [radial,radical,show massiveFrequency 1 k = 1+frequency k from rfl]
  ring

theorem radial_sum (ht : 0 < t) : Summable (radial t) :=
  ((radical_sum ht).sub ((heat_sum ht 1).mul_left t)).congr fun k => (radial_diff t k).symm

def spreadCost := momentCost+traceCost+continuum

theorem spreadCost_pos : 0 < spreadCost := by
  have := continuum_pos
  have := traceCost_positive
  have := momentCost_pos
  unfold spreadCost
  positivity

theorem radial_rate (ht : 0 < t) (hu : t ≤ 1/4) :
    |t^2*radialSum t - 2*continuum| ≤ spreadCost*Real.sqrt t := by
  have hh : radialSum t = radicalSum t - t*scalarTrace t := by
    unfold radialSum radicalSum scalarTrace
    simp_rw [radial_diff]
    rw [(radical_sum ht).tsum_sub ((heat_sum ht 1).mul_left t),tsum_mul_left]
  have h₁ : t ≤ 1 := hu.trans (by norm_num)
  have h₂ : t ≤ Real.sqrt t := by
    exact (Real.le_sqrt ht.le ht.le).mpr (pow_le_of_le_one ht.le h₁ (by decide))
  have h₃ : |t^2*scalarTrace t| ≤ traceCost+continuum :=
    (abs_le.mpr ⟨by
      have h := traceCost_positive
      have hv : 0 ≤ scalarTrace t := tsum_nonneg fun _ => (Real.exp_pos _).le
      have := continuum_pos
      exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity),
      by linarith only [(abs_le.mp (trace_rate ht h₁)).2,
        mul_le_of_le_one_right traceCost_positive.le h₁]⟩)
  rw [hh,show t^2*(radicalSum t-t*scalarTrace t)-2*continuum =
      (t^2*radicalSum t-2*continuum) - t*(t^2*scalarTrace t) by ring]
  refine (abs_sub _ _).trans ((add_le_add (radical_rate ht hu) (show |_ * _| ≤ Real.sqrt t*(traceCost+continuum) from ?_)).trans_eq ?_)
  · rw [abs_mul,abs_of_pos ht]
    exact mul_le_mul h₂ h₃ (abs_nonneg _) (Real.sqrt_nonneg _)
  unfold spreadCost
  ring

end Critical.LinearFlow.Meter.Trace

