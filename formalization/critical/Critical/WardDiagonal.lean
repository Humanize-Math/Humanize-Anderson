import Critical.WardResponse

/-! Quadratic and cubic terms tested against arbitrary Fourier
modes. Only relative mode differences occur in the random factors. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance finiteReturnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Shield.Alarm.Mass

def return₂ (l : I) (x : Ω) (v : UnitTorusL2) : ℂ :=
  ⟪torusOperatorMode 1 l,torusMultiplication (φ.sample W i.ε x) v⟫_ℂ

def return₃ (x : Ω) (v : UnitTorusL2) : ℂ :=
  ⟪v,torusMultiplication (φ.sample W i.ε x) v⟫_ℂ

theorem return₂_partial (l : I) (s : Finset I) (x : Ω) :
    return₂ φ W i l x (partialResponse φ W i Q τ l s x) =
    ∑ j ∈ s, (greenAt Q τ j : ℂ)*monomial φ W i 0 (j-l) x := by
  simp only [return₂,partialResponse,map_sum,map_smul,inner_sum,inner_smul_right,
    ξ_entry,monomial,zero_sub,neg_sub,mul_assoc]

theorem return₃_partial (l : I) (s : Finset I) (x : Ω) :
    return₃ φ W i x (partialResponse φ W i Q τ l s x) =
    ∑ j ∈ s ×ˢ s, (cubicWeight Q τ j : ℂ)*triple φ W i (j.1-l,j.2-l) x := by
  simp only [return₃,partialResponse,Finset.sum_product,map_sum,map_smul,sum_inner,
    inner_sum,inner_smul_left,inner_smul_right,ξ_entry,map_mul,Complex.conj_ofReal,ξ_conj,
    triple,cubicWeight,sub_sub_sub_cancel_right,Complex.ofReal_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_congr rfl fun k _ => by ring

def returnValue (Q : KineticMatrix) (τ g q c : ℝ) (l : I) (x : Ω) (v : UnitTorusL2) : ℂ :=
  (g:ℂ)*ξ φ W i 0 x - ((c-1:ℝ):ℂ) + (q:ℂ)*return₂ φ W i l x v -
    (2*g*(c-1)*greenAt Q τ l : ℝ)*ξ φ W i 0 x + (g*q:ℝ)*return₃ φ W i x v

def diagValue (h : matrixCube Q (1/8)) (τ g q c : ℝ) (l : I) (x : Ω) : ℂ :=
  returnValue φ W i Q τ g q c l x (response φ W i h τ l x)

theorem return_zero (g q c : ℝ) (s : Finset I) (x : Ω) :
    returnValue φ W i Q τ g q c 0 x (partialResponse φ W i Q τ 0 s x) =
      cubicRaw φ W i Q τ g q c s x := by
  simp only [returnValue,cubicRaw,return₂_partial,return₃_partial,sub_zero,cubicSum,
    Wick.series,Prod.mk.eta]

theorem returnValue_limit (h : matrixCube Q (1/8)) (ht : 0 < τ) (g q c : ℝ)
    (l : I) (x : Ω) :
    Tendsto (fun s => returnValue φ W i Q τ g q c l x (partialResponse φ W i Q τ l s x))
      atTop (𝓝 (diagValue φ W i h τ g q c l x)) := by
  have hh : Continuous (returnValue φ W i Q τ g q c l x) := by
    unfold returnValue return₂ return₃
    fun_prop
  exact hh.continuousAt.tendsto.comp (response_limit φ W i h ht l x)

end Critical.Trajectory.FirstContact.Outer
