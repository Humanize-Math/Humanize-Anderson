import Critical.TransitArcReplayResult
import Critical.TransitArcShiftedCell

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcReplayTransportInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcReplayTransportSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}
private theorem op_add_replace' {E : Type*} [AddCommGroup E] (a b c d : E) :
    a + c + d = a + b + d + (c-b) := by abel

theorem replay_law (hs : Secure d t a M) (z z' : Ω) :
    reaction d t a z-reaction d t a z' = reaction d t a z' * ((d.V z'-d.V z)*reaction d t a z) := by
  ext u : 1
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply]
  let A := addBounded (d.A z') (screen t a)
  let v : UnitTorusDomain := ⟨reaction d t a z u,(hs.solve z).1.inDomain u⟩
  have he : A v = u + (d.V z'-d.V z) (v:E₀) := by
    have hu : d.ref.D v + d.V z (v:E₀) + screen t a (v:E₀) = u :=
      (hs.solve z).1.apply_inverse u
    change d.ref.D v + d.V z' (v:E₀) + screen t a (v:E₀) = _
    rw [← hu,ContinuousLinearMap.sub_apply]
    exact op_add_replace' _ _ _ _
  have hx : reaction d t a z' (A v) = (v:E₀) := (hs.solve z').1.inverse_apply v
  rw [he,map_add] at hx
  exact sub_eq_iff_eq_add'.mpr hx.symm


private theorem move_algebra {A : Type*} [Ring A] [Algebra ℂ A]
    {V V' W W' R R' S S' : A} (d : ℂ)
    (hr : R-R' = R'*((V'-V)*R)) (hs : S-S' = S'*((W'-W)*S)) :
    d • (R-S) - d • (R'-S') =
      R' * ((V'-V) * (d • (R-S))) +
      R' * ((d • (V'-W') - d • (V-W)) * S) +
      (d • (R'-S')) * ((W'-W) * S) := by
  rw [← smul_sub,sub_sub_sub_comm R S R' S',hr,hs]
  simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,smul_sub]
  abel


def replaySlope (d e : Modes.Sample Ω) (u : ℝ) (z : Ω) : Op :=
  ((u⁻¹:ℝ):ℂ) • (e.V z-d.V z)

theorem replay_delta (hd : Secure d t a M) (he : Secure e t (a+u • L) M)
    (z z' : Ω) (f : E₀) :
    let Q := replayQuotient d e a L t u
    let Y := replaySlope d e u
    let S := reaction d t a
    let T := reaction e t (a+u • L)
    Q z f - Q z' f =
      T z' ((e.V z'-e.V z) (Q z f)) + T z' ((Y z'-Y z) (S z f)) +
      Q z' ((d.V z'-d.V z) (S z f)) := by
  intro Q Y S T
  exact DFunLike.congr_fun (move_algebra ((u⁻¹:ℝ):ℂ) (replay_law he z z') (replay_law hd z z')) f

theorem replay_symmetric (hd : Secure d t a M) (he : Secure e t (a+u • L) M)
    (z : Ω) : Symmetric (replayQuotient d e a L t u z) := by
  intro f g
  simp only [replayQuotient,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,inner_sub_left,inner_sub_right,
    hd.symmetric z f g,he.symmetric z f g]

def LocalMatch (S T : Op) (y : UnitTorus) (R : ℝ) : Prop :=
  ∀ f, Inside f y R → S f = T f

theorem replay_match (hd : LocalMatch (d.V z) (d.V z') y R)
    (he : LocalMatch (e.V z) (e.V z') y R) (u : ℝ) :
    LocalMatch (replaySlope d e u z) (replaySlope d e u z') y R := by
  intro f hf
  simp only [replaySlope,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,hd f hf,he f hf]

theorem rapid_difference (hw : w ≤ 1) (hw₀ : 0 < w)
    (hS : ‖S‖ ≤ A) (hV : ‖V‖ ≤ A) (hW : ‖W‖ ≤ A)
    (hh : LocalMatch V W y (R/2)) (ht : Rapid T w C κ)
    (hc : 0 ≤ C) (f : E₀) (hf : Inside f y (2*w)) :
    ‖S ((W-V) (T f))‖ ≤ 2*A^2*C*Real.exp (-(κ*(R/w)))*‖f‖ := by
  have ha := (norm_nonneg _).trans hS
  have h₀ : (W-V) (Trajectory.FirstContact.Outer.Residual.cut y R (T f)) = 0 := by
    rw [ContinuousLinearMap.sub_apply,hh _ ?_,sub_self]
    have h₁ := cut_inside y R (T f)
    filter_upwards [h₁] with x hx
    intro hy
    refine hx (fun hx => hy ?_)
    have hx' : dist x y ≤ R/4 := hx
    change dist x y ≤ R/2
    linarith only [hx',show 0 ≤ dist x y from dist_nonneg]
  have he := ht hf R
  have hu := (norm_sub_le W V).trans (add_le_add hW hV)
  have hn : w^2 ≤ 1 := pow_le_one₀ hw₀.le hw
  rw [← sub_zero ((W-V) (T f)),← h₀,← map_sub]
  refine (S.le_of_opNorm_le hS _).trans ((mul_le_mul_of_nonneg_left
    (((W-V).le_of_opNorm_le hu _).trans (mul_le_mul_of_nonneg_left he (by positivity))) ha).trans ?_)
  refine le_trans (b := 2*A^2*C*Real.exp (-(κ*(R/w)))*‖f‖*w^2) (le_of_eq (by ring)) ?_
  exact mul_le_of_le_one_right (by positivity) hn

end Critical.LinearFlow.Meter
