import Critical.OriginTouchTail

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchTrialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchTrialTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable (ψ : UnitTorusMollifier) {l g s K : ℝ} {Λ : Ω → ℝ} 

/-! Trial field and its derivative in a new Gaussian direction. The two
terms where the derivative hits a free leg are paired with the unscaled
quadratic correction. The actual potential need not be linear. -/

def residual (γ : ℝ) (f : H) (z : Ω) :=
  Born.defect (y.a.shortGreen y.s) (y.bare z) (freeNoise φ W i γ z) f

def leading (γ c : ℝ) (f : H) (z : Ω) :=
  freeNoise φ W i γ z (wave φ W i y γ f z) - massDrift c f

def missing (γ c : ℝ) (f : H) (z : Ω) :=
  (y.S:ℂ) • (residual φ W i y γ f z - leading φ W i y γ c f z)

def mixed (γ : ℝ) (f : H) (z : Ω) :=
  (y.S:ℂ) • (freeNoise ψ W i γ z (wave φ W i y γ f z) +
    y.bare z (wave ψ W i y γ f z))

def core (γ : ℝ) (f g : H) (z : Ω) :=
  ⟪state y z f,freeNoise ψ W i γ z (state y z g)⟫_ℂ

def target (γ c : ℝ) (f g : H) (z : Ω) :=
  ⟪lifted φ W i y γ f z,freeNoise ψ W i γ z (lifted φ W i y γ g z)⟫_ℂ +
    ⟪leading φ W i y γ c f z,wave ψ W i y γ g z⟫_ℂ +
    ⟪wave ψ W i y γ f z,leading φ W i y γ c g z⟫_ℂ

def pricePair (γ c : ℝ) (f g : H) (z : Ω) :=
  core W i y ψ γ f g z - target φ W i y ψ γ c f g z

theorem lifted_eq (γ : ℝ) (f : H) (z : Ω) :
    lifted φ W i y γ f z = f + wave φ W i y γ f z := rfl

theorem missing_eq (γ c : ℝ) (f : H) (z : Ω) :
    missing φ W i y γ c f z = changed φ W i y γ c f z - drift y c (wave φ W i y γ f z) := by
  rw [missing,smul_sub,leading,smul_sub]
  change gap φ W i y γ f z - (source φ W i y.S γ z (wave φ W i y γ f z) - drift y c f) = _
  rw [gap_split φ W i y γ c,lifted_eq,map_add]
  abel

theorem state_eq (γ : ℝ) (f : H) (z : Ω) :
    state y z f = lifted φ W i y γ f z + rest φ W i y γ f z := by
  rw [rest,lift_eq,state,lifted_eq]
  abel

theorem rest_eq (γ : ℝ) (f : H) (z : Ω) :
    rest φ W i y γ f z = y.a.shortGreen y.s (residual φ W i y γ f z) +
      y.a.shortGreen y.s (y.bare z (rest φ W i y γ f z)) := by
  have hh := (frozen_steps y z).1
  rw [sub_mul,one_mul] at hh
  have hv := DFunLike.congr_fun hh (residual φ W i y γ f z)
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply] at hv
  have hc : rest φ W i y γ f z = y.G z (residual φ W i y γ f z) :=
    first_residual φ W i y γ f z
  rw [hc]
  exact eq_add_of_sub_eq hv

theorem cross (γ : ℝ) (f g : H) (z : Ω) :
    ⟪rest φ W i y γ f z,freeNoise ψ W i γ z (lifted φ W i y γ g z)⟫_ℂ =
      ⟪residual φ W i y γ f z,wave ψ W i y γ g z⟫_ℂ +
      ⟪rest φ W i y γ f z,freeNoise ψ W i γ z (wave φ W i y γ g z) +
        y.bare z (wave ψ W i y γ g z)⟫_ℂ := by
  rw [lifted_eq,map_add,inner_add_right,inner_add_right]
  conv_lhs => lhs;rw [rest_eq,inner_add_left]
  simp only [wave]
  rw [y.a.sym_short,y.a.sym_short,Contact.bare,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.neg_apply,inner_neg_left,inner_neg_right,y.b.symm]
  ring

theorem cross_scaled (γ c : ℝ) (f g : H) (z : Ω) :
    (y.S:ℂ)*(⟪rest φ W i y γ f z,freeNoise ψ W i γ z (lifted φ W i y γ g z)⟫_ℂ -
      ⟪leading φ W i y γ c f z,wave ψ W i y γ g z⟫_ℂ) =
    ⟪missing φ W i y γ c f z,wave ψ W i y γ g z⟫_ℂ +
      ⟪rest φ W i y γ f z,mixed φ W i y ψ γ g z⟫_ℂ := by
  rw [cross,missing,mixed,inner_smul_left,Complex.conj_ofReal,inner_sub_left,inner_smul_right]
  ring

theorem price_eq (γ c : ℝ) (f g : H) (z : Ω) :
    (y.S:ℂ)*pricePair φ W i y ψ γ c f g z =
    (⟪missing φ W i y γ c f z,wave ψ W i y γ g z⟫_ℂ +
      ⟪rest φ W i y γ f z,mixed φ W i y ψ γ g z⟫_ℂ) +
    conj (⟪missing φ W i y γ c g z,wave ψ W i y γ f z⟫_ℂ +
      ⟪rest φ W i y γ g z,mixed φ W i y ψ γ f z⟫_ℂ) +
    ⟪rest φ W i y γ f z,source ψ W i y.S γ z (rest φ W i y γ g z)⟫_ℂ := by
  rw [← cross_scaled,← cross_scaled,map_mul,Complex.conj_ofReal,map_sub,
    inner_conj_symm,inner_conj_symm,← hermitian,source,ContinuousLinearMap.smul_apply,
    inner_smul_right,pricePair,core,target,state_eq φ W i y γ,state_eq φ W i y γ,
    map_add,inner_add_left,inner_add_right,inner_add_right]
  ring

end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

