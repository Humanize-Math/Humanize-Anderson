import Critical.TangentFlowSpaceCorrection
import Critical.AnnulusContact

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance spaceBalancedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
local notation "State" => Trajectory.Body
variable {Q : KineticMatrix}


open Cubic (Channels readings)
open Cubic.Warm


variable (z : Z) (E : Set Z) (v : State) (M : Z → Op)



variable (U : Z → Op) (c : ℝ)


theorem calibrated_conj (h : ∀ u w, ⟪U z u,w⟫_ℂ = ⟪u,U z w⟫_ℂ)
    (l k : I) : conj (observable a l k (MotionData.sandwich (a.G z) (U z))) =
      observable a k l (MotionData.sandwich (a.G z) (U z)) := by
  change conj ((a.base^2/(shortAt a l*shortAt a k)) •
    ⟪e l,recoil a (-(a.G z*U z*a.G z)) (e k)⟫_ℂ) =
    (a.base^2/(shortAt a k*shortAt a l)) •
    ⟪e k,recoil a (-(a.G z*U z*a.G z)) (e l)⟫_ℂ
  rw [Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal,inner_conj_symm,
    mul_comm (shortAt a k)]
  simp only [recoil,ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply,inner_smul_left,inner_smul_right,
    inner_neg_left,inner_neg_right,Complex.conj_ofReal,green_symm,h]

theorem corrected_price (hu : a.S ≤ 1) (hm : z ∈ E → ∀ u w, ⟪M z u,w⟫_ℂ = ⟪u,M z w⟫_ℂ)
    (h : ∀ u w, ⟪U z u,w⟫_ℂ = ⟪u,U z w⟫_ℂ) (k : I) :
    Columns (correctedBands a E v M U c) a.S k z
      (ordinaryColumn a z k) (adjustedColumn a z E v M U c k) := by
  have he := columns a z E v M hu hm k
  refine ⟨he.left,he.right,fun l => ?_,fun l => price_pair a hu k l _⟩
  have hc : conj ((correctedBands a E v M U c l k).tangent z) =
      (correctedBands a E v M U c k l).tangent z := by
    have h₀ := band_tangent a z E v M U c l k
    have h₁ := band_tangent a z E v M U c k l
    have h₂ := congrArg (conj : ℂ → ℂ) h₀
    rw [map_sub,map_mul,Complex.conj_ofReal,swap_motion a z E v M hm,
      calibrated_conj a z U h,h₁.symm] at h₂
    exact sub_right_inj.mp h₂
  rw [← hc,RCLike.norm_conj]
  exact price_pair a hu k l _

section
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem band_change (a : Contact (ℕ → Ω) δ) (E : Set (ℕ → Ω)) (v : State)
    (M U : (ℕ → Ω) → Op) (c : ℝ) (i k : I)
    (ha : Cubic.Admissible ν₀ (Cubic.readings a.a a.b.V v E M (-a.s) i k)) :
    MotionData.Compensated (P:=P) U a.G c (Cubic.readings a.a a.b.V v E M (-a.s) i k)
      (correctedBands a E v M U c i k) := by
  refine ⟨ha,rfl,fun _ => observable a i k,?_,fun z => band_tangent a z E v M U c i k⟩
  have hv : (Cubic.readings a.a a.b.V v E M (-a.s) i k).value =
      fun z => observable a i k (a.G z) + -observable a i k (a.a.shortGreen a.s) := by
    funext z
    change ⟪e i,arcPotential a.a a.b (-a.s) z (e k)⟫_ℂ = _
    rw [a.arc_field,band_value]
  rw [hv]
  exact ⟨MotionData.Factor.linear _ _ (Lens.Annular.model a).upper⟩
end

end Critical.Shield.Method.Vary.Gauge.Shot
