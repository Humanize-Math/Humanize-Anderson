import Critical.TransitArcReplayTilt
import Critical.TransitArcCellResponse

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcReplayForceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcReplayForceSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

def replayDrive (_hd : Secure d t a M) (X : E₀ → E₀) (L : Coordinates.Kinetic)
    (u : ℝ) (z : Ω) (f : E₀) :=
  X f - screenStep t a L u (reaction d t a z f)

private theorem subtract_screen {F : Type*} [AddCommGroup F] [Module ℂ F]
    (x y b c : F) (r : ℂ) :
    r • (x-(y+b)) - r • (c-b) = r • (x-(y+c)) := by
  rw [← smul_sub]
  congr 1
  abel

theorem replayDrive_eq {M' : ℝ} (hd : Secure d t a M)
    (he : Secure e t (a+u • L) M') (z : Ω) (f : E₀) :
    ((u⁻¹:ℝ):ℂ) • (reaction e t (a+u • L) z f - reaction d t a z f) =
      reaction e t (a+u • L) z (replayDrive hd (sourceChange hd e z u⁻¹) L u z f) := by
  let v := responseState hd z f
  have hh : replayDrive hd (sourceChange hd e z u⁻¹) L u z f =
      ((u⁻¹:ℝ):ℂ) • (f-addBounded (e.A z) (screen t (a+u • L)) v) := by
    rw [replayDrive,sourceChange,screenStep,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply]
    exact subtract_screen f (e.A z v) (screen t a (v:E₀)) (screen t (a+u • L) (v:E₀)) _
  rw [hh,map_smul,map_sub,(he.solve z).1.inverse_apply]
  rfl

theorem replayDrive_source (hd : Secure d t a M)
    (hG : matrixCube G (1/8)) (hH : matrixCube G' (1/8))
    (hD : d.ref.D = (matrixKinetic _ hG).D) (hE : e.ref.D = (matrixKinetic _ hH).D)
    (hh : 0 < h) (hp : matrixCube (blend G G' (h*r)) (1/8)) (z : Ω) :
    sourceChange hd (combined d e (h*r) hp) z h⁻¹ = sourceChange hd e z r := by
  funext f
  have heq : addBounded (d.A z) (screen t a) (responseState hd z f) = f :=
    (hd.solve z).1.apply_inverse f
  rw [sourceChange,sourceChange,combined_apply hG hH hD hE hp,heq,
    ← sub_sub,sub_self,zero_sub,← smul_neg,neg_sub,smul_smul,
    ← Complex.ofReal_mul,inv_mul_cancel_left₀ hh.ne']

def replaySourcePrice (J B D : ℝ) := 16*(1+J*D)+B*D

theorem replay_source_estimate (hd : Secure d t a M) (hM : M ≤ D) (hr : r ≠ 0)
    (hJ : 0 ≤ J) (hb : 0 ≤ B)
    (hG : matrixCube G (1/8)) (hH : matrixCube G' (1/8))
    (hD : d.ref.D = (matrixKinetic _ hG).D) (hE : e.ref.D = (matrixKinetic _ hH).D)
    (hf : ∀ i j, |r| * |G' i j-G i j| ≤ 2)
    (hV : ∀ z, ‖d.V z‖ ≤ J) (hv : ∀ z, |r| * ‖e.V z-d.V z‖ ≤ B)
    (z : Ω) (f : E₀) :
    ‖sourceChange hd e z r f‖ ≤ replaySourcePrice J B D*‖f‖ := by
  have hp := abs_pos.mpr hr
  have h₁ (z : Ω) : ‖e.V z - d.V z‖ ≤ B/|r| := by
    rw [le_div_iff₀ hp,mul_comm]; exact hv z
  have h₂ (i j) : |G' i j - G i j| ≤ 2/|r| :=
    (le_div_iff₀ hp).mpr (by rw [mul_comm];exact hf _ _)
  have hh := hd.amount
  have hx : 0 ≤ D := hh.le.trans hM
  refine (sourceChange_estimate hd hJ (by positivity : 0 ≤ B/|r|) (by positivity : 0 ≤ 2/|r|)
      hV h₁ hH hG hE hD h₂ z r f).trans ?_
  refine le_trans (b := replaySourcePrice J B M*‖f‖) (le_of_eq ?_) ?_
  · unfold replaySourcePrice; field_simp; ring_nf; simp
  unfold replaySourcePrice
  gcongr

end Critical.LinearFlow.Meter
