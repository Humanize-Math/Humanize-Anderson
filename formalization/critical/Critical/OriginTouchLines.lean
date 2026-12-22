import Critical.OriginTouchVelocity

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchLinesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchLinesTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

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
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

open Shield.RollingNoise.Six

def dispatch (d : JetSplit φ) (γ b : ℝ) (F : UnitTorusMollifier → Ω → ℂ) (z : Ω) :=
  ((b/(2*γ^2):ℝ):ℂ)*F φ z + (d.a:ℂ)*F d.up z - (d.b:ℂ)*F d.down z

def massTrial (γ : ℝ) (z : Ω) : ℂ :=
  (y.S:ℂ)⁻¹*(⟪unitVector,unitVector⟫_ℂ +
    ⟪wave φ W i y γ unitVector z,unitVector⟫_ℂ + ⟪unitVector,wave φ W i y γ unitVector z⟫_ℂ)

def massFull (z : Ω) : ℂ :=
  (y.S:ℂ)⁻¹*⟪state y z unitVector,state y z unitVector⟫_ℂ

theorem mass_pair (γ : ℝ) (z : Ω) :
    massFull y z - massTrial φ W i y γ z = massPair φ W i y γ unitVector unitVector z := by
  rw [massFull,massTrial,massPair,mul_sub]

def full (d : JetSplit φ) (γ a b : ℝ) (z : Ω) : ℂ :=
  dispatch φ d γ b (fun ψ => core W i y ψ γ unitVector unitVector) z -
    (a:ℂ)*massFull y z

theorem symmNoise (γ : ℝ) (z : Ω) : RealAdjoint (freeNoise φ W i γ z) := by
  intro f g
  rw [freeNoise,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,torusMultiplication_symmetric _
      (fun x => Complex.conj_eq_iff_im.mpr (φ.sample_real W i.ε z x))]

theorem symmMass (c : ℝ) : RealAdjoint (massDrift c) := by
  intro f g
  simp only [massDrift,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem symmDrag (d : JetSplit φ) (γ b : ℝ) (z : Ω) :
    RealAdjoint (drag φ W i d γ b z) := by
  intro f g
  simp only [drag,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    symmNoise φ W i γ z f g,symmNoise d.up W i γ z f g,symmNoise d.down W i γ z f g]

theorem derivative_eq (d : JetSplit φ) (γ c a b : ℝ) (z : Ω) :
    derivative φ W i y d γ c a b z =
      dispatch φ d γ b (fun ψ => target φ W i y ψ γ c unitVector unitVector) z -
        (a:ℂ)*massTrial φ W i y γ z := by
  have hk : RealAdjoint (y.a.shortGreen y.s) := y.a.sym_short _
  rw [derivative,diagonal,sandwich hk (symmNoise φ W i γ z) (symmMass c)
    (symmDrag φ W i d γ b z),massDot,mass_entry]
  congr 1
  · exact trial_linear (y.a.shortGreen y.s) (freeNoise φ W i γ z) (massDrift c)
      (freeNoise φ W i γ z) (freeNoise d.up W i γ z) (freeNoise d.down W i γ z)
      (b/(2*γ^2)) d.a d.b unitVector
  · rw [massTrial,Complex.ofReal_div,div_eq_mul_inv,mul_assoc]
    rfl

theorem full_diff (d : JetSplit φ) (γ c a b : ℝ) (z : Ω) :
    full φ W i y d γ a b z-derivative φ W i y d γ c a b z =
      dispatch φ d γ b (fun ψ => pricePair φ W i y ψ γ c unitVector unitVector) z -
      (a:ℂ)*massPair φ W i y γ unitVector unitVector z := by
  rw [full,derivative_eq,← mass_pair]
  simp only [dispatch,pricePair]
  ring

theorem diagonal_real {M : Op} (h : RealAdjoint M) (f : H) :
    conj ⟪f,M f⟫_ℂ = ⟪f,M f⟫_ℂ := by rw [inner_conj_symm,h f f]
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

