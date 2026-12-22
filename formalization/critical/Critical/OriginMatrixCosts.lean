import Critical.OriginMatrixOperator

/-! The two cross terms use a single mode. The term quadratic in
the corrected wave is estimated only after the finite difference. -/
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

def edgeAt (v : State) (j : I) (z : Z) :=
  ⟪liftOp a z (e j),((2*principalAt v j : ℝ):ℂ) • e j⟫_ℂ

def matrixError (v : State) (j : I) (z : Z) :=
  edgeAt a v j z - matrixQuad a v j z

theorem principal_bound (v : State) (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    |principalAt v k| ≤ 512*‖Trajectory.Body.kinetic v‖ := by
  have hh := matrixSymbol_change (norm_nonneg _) (cube v le_rfl) k
  rw [principal_eq,abs_neg] at hh
  change frequency k ≤ 128 at hk
  refine hh.trans ?_
  linarith only [mul_le_mul_of_nonneg_left hk (norm_nonneg (Trajectory.Body.kinetic v))]

theorem edge_cost (v : State) (hk : squareSum (periodicFrequency 1 k) ≤ 128)
    (hx : ShiftTests P (liftOp a) k r C) :
    Majorized P (edgeAt a v k) (C*(1024*‖Trajectory.Body.kinetic v‖)) := by
  let L := 1024*‖Trajectory.Body.kinetic v‖
  have hl : 0 ≤ L := by unfold L; positivity
  have ht : Tested P (fun _ => ((2*principalAt v k : ℝ):ℂ) • e k) L := by
    refine ⟨fun _ => L,⟨hl,fun _ => hl,measurable_const,integrable_const _,by simp⟩,fun _ => ?_⟩
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num :
      (0:ℝ) < 2),(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one]
    dsimp only [L]
    linarith only [principal_bound v hk]
  exact hx.zero.pair ht

theorem matrix_cost (v : State) (hq : matrixCube Q (1/8))
    (ha : a.a = matrixHeat Q hq) (hk : squareSum (periodicFrequency 1 k) ≤ 128)
    (hx : ShiftTests P a.field k (Real.sqrt a.S) D)
    (hy : ∀ l, squareSum (periodicFrequency 1 l) ≤ 128 →
      ShiftTests P (liftOp a) l (Real.sqrt a.S) C) :
    Majorized P (deltaC (matrixError a v) k)
      ((4096*C+1600000*a.S*D*C)*‖Trajectory.Body.kinetic v‖) := by
  have hz : squareSum (periodicFrequency 1 (0:I)) ≤ 128 := by
    norm_num [squareSum,periodicFrequency,gridPoint]
  have hm := negative_small k hk
  have hc := (((edge_cost a v hm (hy _ hm)).sub
    (edge_cost a v hz (hy _ hz)).twice).add (edge_cost a v hk (hy _ hk))).sub
    (jet_cost a v hq ha hk hx (hy _ hm))
  have he : deltaC (matrixError a v) k = fun z =>
      edgeAt a v (-k) z - 2*edgeAt a v 0 z + edgeAt a v k z - deltaC (matrixQuad a v) k z := by
    funext z
    unfold deltaC matrixError
    ring
  rw [he]
  convert hc using 1
  ring

theorem matrix_response (z : Z) (v : State) (j : I) :
    testingAt v 0 (waveAt a z j) = principalAt v j + (matrixError a v j z).re := by
  have he := testing_expand a v 0 0 j (correctionAt a z j)
  simp only [diagonalPart,potentialCross,Complex.ofReal_zero,zero_smul,zero_add,sub_zero,
    obs_real,ContinuousLinearMap.zero_apply,inner_zero_left,Complex.zero_re] at he
  rw [waveAt,he,matrixError,Complex.sub_re,edgeAt,inner_smul_right,
    Complex.re_ofReal_mul,testingAt,matrixQuad,correction_eq]
  simp only [ContinuousLinearMap.zero_apply,add_zero]
  ring

end Critical.Shield.Method.Vary.Gauge.Shot
