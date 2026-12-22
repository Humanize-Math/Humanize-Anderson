import Critical.OriginPointCost
import Critical.OriginMatrixMeter

/-! Deterministic and averaged estimates for the three unmixed
parts of the constant-mode derivative. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
local notation "State" => Trajectory.Body
variable {Q : KineticMatrix}

theorem point_square (hr : 0 ≤ r) (hx : ShiftTests P (liftOp a) 0 r C)
    (u : ℝ) (hu : 0 ≤ u) :
    Majorized P (fun z => -(u:ℂ)*(waveSquare a 0 z-1)) (u*(C*(2+C))) := by
  have ht := tested_unit P (shift (-(0:I))) (e 0)
    ((torusOperatorMode_orthonormal 1).norm_eq_one 0).le hr
  have hh : Majorized P (fun z => waveSquare a 0 z-1) (C*(2+C)) := by
    have he : (fun z => waveSquare a 0 z-1) = fun z =>
        ⟪liftOp a z (e 0),(1 + liftOp a z) (e 0)⟫_ℂ + ⟪(1:Op) (e 0),liftOp a z (e 0)⟫_ℂ := by
      funext z
      simp only [waveSquare,wave_formula,ContinuousLinearMap.add_apply,
        ContinuousLinearMap.one_apply,inner_add_left,inner_add_right]
      simp only [inner_self_eq_norm_sq_to_K,(torusOperatorMode_orthonormal 1).norm_eq_one,RCLike.ofReal_one]
      ring
    rw [he,show C*(2+C)=C*(1+C)+1*C by ring]
    exact (hx.zero.pair (ht.add hx).zero).add (ht.zero.pair hx.zero)
  obtain ⟨f,hi,hl,hf⟩ := hh
  refine ⟨fun z => u*f z,hi.const_mul _,?_,fun z => ?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hl hu
  · rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left (hf z) hu

theorem point_matrix (v : State) (hq : matrixCube Q (1/8))
    (ha : a.a = matrixHeat Q hq) (hx : ShiftTests P a.field 0 (Real.sqrt a.S) D)
    (hy : ShiftTests P (liftOp a) 0 (Real.sqrt a.S) C) :
    Majorized P (matrixError a v 0)
      ((1024*C+400000*D*C)*‖Trajectory.Body.kinetic v‖) := by
  have hk : squareSum (periodicFrequency 1 (0:I)) ≤ 128 := by
    norm_num [squareSum,periodicFrequency,gridPoint]
  have hu := jetFree_smooth v hq a.positive (negative_small _ hk)
  have hc := (hx.left (fun _ => hu) (Real.sqrt_nonneg _) (by positivity)).zero.pair hy.zero
  have he := (edge_cost a v hk hy).sub hc
  have hh : matrixError a v 0 = fun z => edgeAt a v 0 z -
      ⟪(jetFree v Q hq a.S a.positive * a.field z) (e 0),liftOp a z (e 0)⟫_ℂ := by
    funext z
    simp only [matrixError,matrixQuad,kinetic_action a v hq ha,correction_eq,
      ContinuousLinearMap.mul_apply]
  rw [hh]
  convert he using 1
  ring

theorem point_noise {X : Z → Op} (hr : 0 ≤ r) (hd : 0 ≤ D)
    (hx : ∀ z, ‖X z‖ ≤ D) (hc : ∀ z, bracket (shift (-(0:I))) (X z) = 0)
    (hy : ∀ z f g, ⟪X z f,g⟫_ℂ = ⟪f,X z g⟫_ℂ)
    (hp : ShiftTests P (liftOp a) 0 r C) (hq : ShiftTests P X 0 r t) :
    Majorized P (fun z => quadratic (X z) (e 0) - sandwiched a X 0 z) (4*D*C^2+2*t*C) := by
  have ht (z) : SmoothAt (shift (-(0:I))) (X z) r D := by
    refine ⟨hx z,?_,?_⟩
    · rw [hc,norm_zero]; positivity
    · rw [double,hc,Outer.Modulation.bracket,zero_mul,mul_zero,sub_zero,norm_zero]; positivity
  have hb := ((hp.left ht hr hd).zero.pair hp.zero).add
    ((hq.zero.pair hp.zero).add (hp.zero.pair hq.zero))
  have hh : (fun z => quadratic (X z) (e 0) - sandwiched a X 0 z) = fun z =>
      -(⟪(X z * liftOp a z) (e 0),liftOp a z (e 0)⟫_ℂ +
        (⟪X z (e 0),liftOp a z (e 0)⟫_ℂ + ⟪liftOp a z (e 0),X z (e 0)⟫_ℂ)) := by
    funext z
    simp only [sandwiched,quadratic,wave_formula,ContinuousLinearMap.mul_apply,map_add,
      inner_add_left,inner_add_right,hy]
    ring
  rw [hh,show 4*D*C^2+2*t*C=4*(D*C)*C+(t*C+C*t) by ring]
  obtain ⟨f,hi,hl,hf⟩ := hb
  exact ⟨_,hi,hl,fun z => (norm_neg _).trans_le (hf z)⟩

end Critical.Shield.Method.Vary.Gauge.Shot
