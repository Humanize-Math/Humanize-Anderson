import Critical.FastWaveMove

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastWaveVarianceSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastWaveVarianceOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

open ProbabilityTheory
variable {g u : ℝ} {Y T : Ω → ℝ}

theorem variance_from_square (h : MemLp X 2 μ) (c : ℝ) :
    variance X μ ≤ ∫ z, (X z-c)^2 ∂μ := by
  let Y := fun z => X z-c
  have hh : MemLp Y 2 μ := h.sub (memLp_const c)
  have he : variance X μ = variance Y μ := by
    rw [variance_eq_integral h.aestronglyMeasurable.aemeasurable,
      variance_eq_integral hh.aestronglyMeasurable.aemeasurable]
    unfold Y
    rw [integral_sub (h.integrable one_le_two) (integrable_const _),
      integral_const,measureReal_univ_eq_one,one_smul]
    exact integral_congr_ae (ae_of_all _ fun z => by dsimp only; ring)
  exact he.trans_le (variance_le_expectation_sq hh.aestronglyMeasurable)

theorem product_gap (h : MemLp X 2 μ) (hv : variance X μ = 1)
    (hy : MemLp Y 2 μ) (hT : MemLp T 2 μ)
    (hA : 0 < A) (hB : 0 < B) (hg : |g| ≤ A) (hu : |u| ≤ A)
    (hY : variance (fun z => Y z - g*X z) μ ≤ B^2)
    (hU : variance (fun z => T z - u*X z) μ ≤ B^2) :
    |cov μ Y Y - g^2| + |2*cov μ Y T - 2*g*u| ≤ 6*A*B+3*B^2 := by
  have hh (q : ℝ) (hq : |q| ≤ A) : variance (fun z => q*X z) μ ≤ A^2 := by
    rw [variance_mul,hv,mul_one,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hq _
  have he := jump_cost (h.const_mul g) hy (h.const_mul u) hT hA hB
    (hh g hg) (hh u hu) hY hU
  simp only [cov_scale_left,cov_scale_right,cov_self h,hv,mul_one] at he
  rw [sq,mul_assoc 2,mul_comm g u]
  exact he

/-- At deterministic start the constant-mode test sees the scalar
Gaussian directly. The same noise occurs in both affine terms. -/
theorem Secure.bare_cost (h : Secure d t a M) (hp : Mark P)
    (hx : MemLp X 2 μ) (hv : variance X μ = 1)
    (hA : 0 < A) (hB : 0 < B) (hg : |g| ≤ A) (hu : |u| ≤ A)
    (hY : variance (fun z => ordinary d t a 0 z - g*X z) μ ≤ B^2)
    (hU : variance (fun z => observed d t a L P σ z - u*X z) μ ≤ B^2) :
    |primary μ d t a - g^2| + |velocity μ d t a L P σ - 2*g*u| ≤ 6*A*B+3*B^2 :=
  product_gap hx hv (h.ordinary_mem 0) (h.observed_mem L hp σ) hA hB hg hu hY hU

variable {V : Fast} {K ε : ℝ}

omit [IsProbabilityMeasure μ] in
theorem bare_close (hn : 0 < N) (hw : 0 < W)
    (h : |primary μ d t a - g^2| +
      |velocity μ d t a L P (W/N) - 2*g*u| ≤ K)
    (hk : N*K ≤ ε) (hg : V.1 = W*(2*g*u)) (hl : V.2 = (W/N) • L)
    (hv : |N*(2*g*u)|+ε ≤ H) (hL : ‖L‖ ≤ H)
    (he : ‖x-a‖ ≤ ε) (hm : (N*g^2,x) ∈ box D)
    (hd : (N*primary μ d t a,a) ∈ box D) :
    Close (N*g^2,x) V a L (primary μ d t a) (velocity μ d t a L P (W/N)) W N D ε H := by
  let v := velocity μ d t a L P (W/N)
  have hf : |primary μ d t a - g^2| ≤ K := (le_add_of_nonneg_right (abs_nonneg _)).trans h
  have hj : |v-2*g*u| ≤ K := (le_add_of_nonneg_left (abs_nonneg _)).trans h
  have hp := (norm_nonneg _).trans he
  refine ⟨hm,hd,?_,he,?_,?_,?_,hL⟩
  · rw [← mul_sub,abs_mul,abs_of_pos hn,abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left hf hn.le).trans hk
  · rw [hg,← mul_sub,abs_mul,abs_of_pos hw,abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left hj hw.le).trans
      ((le_of_eq (show W*K = (N*K)*(W/N) by field_simp; ring)).trans
        (mul_le_mul_of_nonneg_right hk (div_pos hw hn).le))
  · rw [hl,sub_self,norm_zero]
    exact mul_nonneg hp (div_pos hw hn).le
  have hi := abs_add_le (N*(2*g*u)) (N*(v-2*g*u))
  rw [← mul_add,add_sub_cancel,abs_mul N (v-_),abs_of_pos hn] at hi
  exact hi.trans ((add_le_add le_rfl ((mul_le_mul_of_nonneg_left hj hn.le).trans hk)).trans hv)

end Critical.LinearFlow.Meter

