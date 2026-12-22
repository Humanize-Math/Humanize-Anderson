import Critical.BornTrial
import Critical.BornSum

/-! Second differences of a quadratic observation can be placed on
the two tested vectors. Each factor sees only shifts in one direction. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modSplitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modSplitTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}

section
variable {E : Type*} [Ring E] (T : E)

def bracket (U : E) := U*T-T*U

theorem bracket_one : bracket T 1 = 0 := by simp [bracket]
theorem bracket_add (U V : E) : bracket T (U+V) = bracket T U + bracket T V := by
  simp only [bracket,add_mul,mul_add];abel

theorem bracket_sub (U V : E) : bracket T (U-V) = bracket T U - bracket T V := by
  simp only [bracket,sub_mul,mul_sub];abel

theorem bracket_mul (U V : E) :
    bracket T (U*V) = bracket T U*V + U*bracket T V := by
  simp only [bracket,sub_mul,mul_sub,mul_assoc];abel

def double (U : E) := bracket T (bracket T U)

theorem double_mul (U V : E) :
    double T (U*V) = (double T U*V + bracket T U*bracket T V) +
      (bracket T U*bracket T V + U*double T V) := by
  rw [double,bracket_mul,bracket_add,bracket_mul,bracket_mul, double, double]

end

def secondPair (N M X Y : Op) (f g : H) :=
  ⟪X (N (N f)), Y g⟫_ℂ - 2*⟪X (N f), Y (M g)⟫_ℂ + ⟪X f,Y (M (M g))⟫_ℂ

theorem second_pair (h : ∀ a b : H, ⟪N a,b⟫_ℂ = ⟪a,M b⟫_ℂ)
    (X Y : Op) (f g : H) :
    secondPair N M X Y f g = ⟪double N X f,Y g⟫_ℂ -
      2*⟪bracket N X f,bracket M Y g⟫_ℂ + ⟪X f,double M Y g⟫_ℂ := by
  simp only [secondPair,double,bracket,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply,map_sub,inner_sub_left,inner_sub_right,h]
  ring

theorem split_pair {U K R Y D : Op} (hl : (1-K*U)*R = K) (hr : R*(1-U*K) = K)
    (hk : ∀ u v : H, ⟪u,K v⟫_ℂ = ⟪K u,v⟫_ℂ) (hy : ∀ u v : H, ⟪u,Y v⟫_ℂ = ⟪Y u,v⟫_ℂ)
    (hu : ∀ u v : H, ⟪u,U v⟫_ℂ = ⟪U u,v⟫_ℂ) (f g : H) :
    let V := K*Y
    let T := 1+V
    let F := U*T-Y
    let Z := U+U*R*U-Born.polynomial K Y D
    secondPair N M 1 Z f g =
      secondPair N M T ((U-Y+D)*T) f g - secondPair N M V (D*V) f g +
        secondPair N M F (R*F) f g := by
  intro V T F Z
  have he (u v : H) : ⟪u,Z v⟫_ℂ =
      ⟪T u,((U-Y+D)*T) v⟫_ℂ - ⟪V u,(D*V) v⟫_ℂ + ⟪F u,(R*F) v⟫_ℂ :=
    Born.trial_pair hl hr hk hy hu D u v
  simp only [secondPair,ContinuousLinearMap.one_apply,he]
  ring

end Critical.Trajectory.FirstContact.Outer.Modulation
