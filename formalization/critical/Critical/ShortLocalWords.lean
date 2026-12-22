import Critical.ShortLocalPaid

/-! The two exterior rows and the resolvent-change input factor
through one cutoff on the right, taking the adjoint of the left row. -/
noncomputable section
namespace Critical.ShortTest.ShortAt.Locality
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open Trajectory.FirstContact Decay RealAxis.HeatSymbol Shield.Alarm.Mass
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000

variable {l : C(UnitTorus,ℝ)} {S T : UnitTorusOperator} {δ κ w M N K c B : ℝ}


variable (Q G J R O W B₀ : UnitTorusOperator)

def left := G.adjoint*(Q*Q) + G.adjoint*(O.adjoint*R.adjoint)*(Q*(Q*Q))
def right := G*(Q*Q) + (G*O*J)*(Q*(Q*Q))
def far := W*(1 + (O*Q)*J)*(Q*(Q*Q))

theorem left_eq : (Sides.X Q B₀ G R O).adjoint = left Q G R O*B₀ := by
  have he (A B : UnitTorusOperator) : (A*B).adjoint = B.adjoint*A.adjoint :=
    ContinuousLinearMap.adjoint_comp A B
  simp only [Sides.X,Sides.T,Sides.A,left,map_add,he,ContinuousLinearMap.adjoint_adjoint,
    add_mul,mul_assoc]

theorem right_eq : Sides.Y Q B₀ G J O = right Q G J O * B₀ := by
  simp only [Sides.Y,Sides.T,Sides.A,right,add_mul,mul_assoc]

theorem far_eq : W*(1+(O*Q)*J)*Sides.T Q B₀ = far Q J O W * B₀ := by
  simp only [Sides.T,Sides.A,far,mul_assoc]

variable {Q G J R O W B₀} {r : ℝ}

private theorem sum_pay (hr : 2 ≤ r) :
    r*(r*r) + r*(r*r)*(r*(r*r)) ≤ r^9 := by
  have h₀ : 1 ≤ r := by linarith
  calc
    _ = r^3 + r^6 := by ring
    _ ≤ r^6+r^6 := add_le_add_right (pow_le_pow_right₀ h₀ (by decide : 3 ≤ 6)) _
    _ ≤ r^7 := by rw [← two_mul,pow_succ' r 6]; exact mul_le_mul_of_nonneg_right hr (by positivity)
    _ ≤ _ := pow_le_pow_right₀ h₀ (by decide)

theorem left_pair (hr : 2 ≤ r) (hq : Pair l Q r) (hg : Pair l G r)
    (hu : Pair l R r) (ho : Pair l O r) :
    Pair l (left Q G R O) (r^9) :=
  ((hg.adjoint.mul (hq.mul hq)).add ((hg.adjoint.mul (ho.adjoint.mul hu.adjoint)).mul
    (hq.mul (hq.mul hq)))).mono (sum_pay hr)

theorem right_pair (hr : 2 ≤ r) (hq : Pair l Q r) (hg : Pair l G r)
    (hj : Pair l J r) (ho : Pair l O r) :
    Pair l (right Q G J O) (r^9) :=
  ((hg.mul (hq.mul hq)).add (((hg.mul ho).mul hj).mul
    (hq.mul (hq.mul hq)))).mono (by rw [mul_assoc r r r]; exact sum_pay hr)

theorem far_pair (hr : 2 ≤ r) (hq : Pair l Q r) (hj : Pair l J r)
    (ho : Pair l O r) (hw : Pair l W r) :
    Pair l (far Q J O W) (r^9) := by
  apply ((hw.mul ((pair_one l).add ((ho.mul hq).mul hj))).mul (hq.mul (hq.mul hq))).mono
  have h₀ : 1 ≤ r := by linarith
  calc
    _ = r^4 + r^7 := by ring
    _ ≤ r^7+r^7 := add_le_add_right (pow_le_pow_right₀ h₀ (by decide : 4 ≤ 7)) _
    _ ≤ r^8 := by rw [← two_mul,pow_succ' r 7]; exact mul_le_mul_of_nonneg_right hr (by positivity)
    _ ≤ _ := pow_le_pow_right₀ h₀ (by decide)

theorem left_tail (hw : 0 < w) (hu : stretch N*w ≤ 1) (hk : 0 < κ)
    {C : ℝ} (h : Paid N κ C δ K)
    (hp : Pair (Decay.radial 0 (stretch N*w) κ) (left Q G R O) (Real.exp N^9)) :
    let X := Sides.X Q (cutWeight hw N) G R O
    ‖X-X*middleCut N w‖ ≤ outside N K := by
  intro X
  rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (X-X*middleCut N w),
    map_sub,show (X*middleCut N w).adjoint = (middleCut N w).adjoint * X.adjoint from
      ContinuousLinearMap.adjoint_comp X _,middleCut,cellProject_adjoint]
  unfold X
  rw [left_eq]
  exact paid_rows hw hu hk h hp

end Critical.ShortTest.ShortAt.Locality
