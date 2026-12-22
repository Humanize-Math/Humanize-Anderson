import Critical.TransitArcCellTravel
import Critical.TransitArcCellApprox
import Critical.TransitArcCellRapid

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance firstCellTransportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance firstCellTransportTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 530000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {f g : H} {A B C D r : ℝ} {X : Ω → ℂ}

open TwoLoop.Return
open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
local notation "Z₀" => Tape 0
variable {R : ℝ} {x y : UnitTorus} {T₀ : Ω → Z₀}
variable {V S W : Z₀ → Op}


variable {S₀ S₁ : Op} {L₀ L₁ Q Y : Z₀ → Op} {J U₀ δ ε : ℝ}

open LinearFlow.Meter

def ResolventLaw (V S : Z₀ → Op) : Prop :=
  ∀ z z', S z-S z' = S z' * ((V z'-V z) * S z)

private theorem op_add_replace' {E : Type*} [AddCommGroup E] (a b c d : E) :
    a + c + d = a + b + d + (c-b) := by abel

theorem reaction_law {d : Modes.Sample Z₀} {a : Coordinates.Kinetic}
    {t M : ℝ} (hs : Secure d t a M) :
    ResolventLaw d.V (reaction d t a) := by
  intro z z'
  ext u : 1
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply]
  let A := addBounded (d.A z') (screen t a)
  let v : UnitTorusDomain := ⟨reaction d t a z u,(hs.solve z).1.inDomain u⟩
  have he : A v = u + (d.V z'-d.V z) (v:H) := by
    have hu : d.ref.D v + d.V z (v:H) + screen t a (v:H) = u :=
      (hs.solve z).1.apply_inverse u
    change d.ref.D v + d.V z' (v:H) + screen t a (v:H) = _
    rw [← hu,ContinuousLinearMap.sub_apply]
    exact op_add_replace' _ _ _ _
  have hx : reaction d t a z' (A v) = (v:H) := (hs.solve z').1.inverse_apply v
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

private theorem jet_algebra {A : Type*} [Ring A] {V V' R R' : A} (T : A)
    (hr : R-R' = R'*((V'-V)*R)) :
    R*(T*R) - R'*(T*R') =
      R'*((V'-V)*(R*(T*R))) + R'*(0*(R:A)) + (R'*(T*R'))*((V'-V)*R) := by
  calc
    _ = (R-R')*(T*R) + R'*(T*(R-R')) := by rw [sub_mul,mul_sub,mul_sub,sub_add_sub_cancel]
    _ = _ := by rw [hr]; simp only [mul_assoc,zero_mul,mul_zero,add_zero]

def jetLink (S : Z₀ → Op) (T : Op) (z : Z₀) := S z * (T * S z)

theorem ResolventLaw.delta (hs : ResolventLaw V L₁) (ht : ResolventLaw W L₀)
    (d : ℝ) (z z' : Z₀) (u : H) :
    let Q := cellDiff d L₁ L₀
    let Y := cellDiff d V W
    Q z u - Q z' u =
      L₁ z' ((V z'-V z) (Q z u)) + L₁ z' ((Y z'-Y z) (L₀ z u)) +
      Q z' ((W z'-W z) (L₀ z u)) := by
  intro Q Y
  exact DFunLike.congr_fun (move_algebra (d:ℂ) (hs z z') (ht z z')) u

theorem ResolventLaw.jet (hs : ResolventLaw V S) (T : Op) (z z' : Z₀) (u : H) :
    let Q := jetLink S T
    let Y := fun _ : Z₀ => (0:Op)
    Q z u - Q z' u =
      S z' ((V z'-V z) (Q z u)) + S z' ((Y z'-Y z) (S z u)) +
      Q z' ((V z'-V z) (S z u)) := by
  intro Q Y
  rw [show Y z'-Y z = 0 from sub_self _]
  exact DFunLike.congr_fun (jet_algebra T (hs z z')) u

end Residual
end Critical.Trajectory.FirstContact.Outer
