import Critical.TangentFlowSpaceRecoil

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance spaceHeatingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable (hu : a.S ≤ 1)

variable (E : Set Z) (M U : Z → Op) (v : State) (c : ℝ)

/-- The calibrated derivative of the exterior heated kernel includes the
    unrestricted Gaussian noise derivative on the exceptional set as well. -/
def adjustedProbe (L : Tap) : Cubic.Slot Z :=
  ⟨(probeRead a hu E M v L).value,
   fun z => (probeRead a hu E M v L).tangent z -
      (c:ℂ)*L (adaptation a hu (MotionData.sandwich (a.G z) (U z)))⟩

theorem adjustedProbe_safe (L : Tap) {z : Z} (hz : z ∈ E) :
    (adjustedProbe a hu E M U v c L).tangent z =
       L (Cubic.Warm.smoothing (show 0 < a.S/2/32 by have := a.positive; positivity)
         (Cubic.Warm.adapted a.a a.positive hu a.base
           (sandwich a z v (M z - (c:ℂ) • U z)))) := by
  have he : sandwich a z v (M z - (c:ℂ) • U z) =
      sandwich a z v (M z) - (c:ℂ) • recoil a (MotionData.sandwich (a.G z) (U z)) := by
    change _ = _ - (c:ℂ) • recoil a (-(a.G z*U z*a.G z))
    unfold sandwich recoil
    simp only [mul_add,mul_sub,sub_mul,add_mul,mul_smul_comm,smul_mul_assoc,smul_neg,smul_add,
      add_smul,smul_sub,Complex.ofReal_neg,neg_smul]
    rw [smul_comm (c:ℂ) (((a.base^2)⁻¹:ℝ):ℂ)]
    abel
  rw [he]
  simp only [adjustedProbe,probeRead,Set.indicator_of_mem hz,adapted,mul_smul_comm,
    smul_mul_assoc,sub_mul,mul_sub,smul_sub,map_sub,adaptation,ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk,AddHom.coe_mk]
  rw [smul_comm _ (c:ℂ)]
  simp only [map_smul,smul_eq_mul]

section
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem probe_change (a : Contact (ℕ → Ω) δ) (hu : a.S ≤ 1) (E : Set (ℕ → Ω))
    (M U : (ℕ → Ω) → Op) (v : State) (c : ℝ) (L : Tap)
    (ha : Cubic.Admissible ν₀ (probeRead a hu E M v L)) :
    MotionData.Compensated (P:=P) U a.G c (probeRead a hu E M v L)
      (adjustedProbe a hu E M U v c L) := by
  let T := (L.comp (adaptation a hu)).restrictScalars ℝ
  refine ⟨ha,rfl,fun _ => T,?_,fun z => sub_sub_cancel _ _⟩
  have hv : (probeRead a hu E M v L).value =
      fun z => T (a.G z) + -T (a.a.shortGreen a.s) := by
    funext z
    rw [← sub_eq_add_neg,← map_sub]
    change _ = L (adaptation a hu _)
    rw [adapted_value]
    rfl
  rw [hv]
  exact ⟨MotionData.Factor.linear _ _ (Lens.Annular.model a).upper⟩

end
end Critical.Shield.Method.Vary.Gauge.Shot
