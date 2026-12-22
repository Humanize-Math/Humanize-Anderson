import Critical.AnnulusFreePointReport

noncomputable section
namespace Critical.Tangent.FreeSum.View
open PAM4D MeasureTheory Metric FixedMass Set
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance whirlCellSquareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlCellSquareVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000
local notation "α" => UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "K" => UnitTorusOperator
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

variable {n : ℕ} {N θ : ℝ} (v : View n N θ)


variable [NeZero n]


local notation "t₀" => 1/(n:ℝ)
local notation "E₀" => α × α



omit [NeZero n] in
theorem point_near {ℓ : ℝ} (hn : (0:ℝ) < n) (hℓ : 1 ≤ ℓ)
    (x : UnitTorus) (i : Cell n) (p : E₀) (hp : p ∈ closure (patch (t₀) ℓ 0)) :
    dist (baseAt x i p).1 (tile x i) ≤ 3/2*(ℓ*(t₀)) ∧
    dist (baseAt x i p).2 (tile x i) ≤ 3/2*(ℓ*(t₀)) := by
  have hc : closure (patch (t₀) ℓ 0) ⊆
      {q : E₀ | dist q.1 0 ≤ (t₀)/2} ∩ {q : E₀ | dist q.1 q.2 ≤ ℓ*(t₀)} :=
    closure_minimal (fun _ h => ⟨h.1.le, h.2⟩)
      ((isClosed_le (continuous_fst.dist continuous_const) continuous_const).inter
        (isClosed_le (continuous_fst.dist continuous_snd) continuous_const))
  obtain ⟨ha,hb⟩ := hc hp
  have ht : 0 < (t₀) := by positivity
  have hx := le_mul_of_one_le_left ht.le hℓ
  change dist p.1 0 ≤ (t₀)/2 at ha
  change dist p.1 p.2 ≤ ℓ*(t₀) at hb
  have he (y : UnitTorus) : dist (y+tile x i) (tile x i) = dist y 0 := by
    simpa only [zero_add] using dist_add_right y 0 (tile x i)
  change dist (p.1+tile x i) _ ≤ _ ∧ dist (p.2+tile x i) _ ≤ _
  rw [he,he]
  refine ⟨by linarith only [ha,ht,hx],(dist_triangle p.2 p.1 _).trans ?_⟩
  rw [dist_comm p.2 p.1]
  linarith only [ha,hb,hx]

end Critical.Tangent.FreeSum.View
