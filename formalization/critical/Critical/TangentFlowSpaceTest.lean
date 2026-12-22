import Critical.TangentFlowSpaceVanish

/-! Differentiated complex observations of one screened inverse. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)


namespace Shot

variable {g : Gauge W φ m B A} {U : (ℕ → Ω) → Operator}


namespace MotionData
variable {d : MotionData g U} {v : (ℕ → Ω) → Operator} {F G : (ℕ → Ω) → ℂ} {D E : (ℕ → Ω) → Operator →L[ℝ] ℂ}

/-- The same complex reading is used on every tape in the range of v. -/
structure Factor (v : (ℕ → Ω) → Operator) (F : (ℕ → Ω) → ℂ) (D : (ℕ → Ω) → Operator →L[ℝ] ℂ) where
  read : Operator → ℂ
  actual : ∀ z, read (v z) = F z
  smooth : ContDiff ℝ 1 read
  derivative : ∀ z, HasFDerivAt read (D z) (v z)
  bound : ∃ L : ℝ, 0 ≤ L ∧ ∀ z, ‖F z‖ ≤ L ∧ ‖D z‖ ≤ L ∧
    ∀ x, ‖F z - F x‖ ≤ L * ‖v z - v x‖

namespace Factor

def linear (c : Operator →L[ℝ] ℂ) (b : ℂ) (hv : ∀ z, ‖v z‖ ≤ K) :
    Factor v (fun z => c (v z) + b) (fun _ => c) where
  read x := c x + b
  actual _ := rfl
  smooth := c.contDiff.add contDiff_const
  derivative z := c.hasFDerivAt.add_const _
  bound := by
    refine ⟨max (‖c‖*K + ‖b‖) ‖c‖,le_max_of_le_right (norm_nonneg c),fun z => ⟨?_,le_max_right _ _,?_⟩⟩
    · exact le_max_of_le_left ((norm_add_le _ _).trans (add_le_add
        ((c.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hv _) (norm_nonneg _))) le_rfl))
    · intro x
      rw [add_sub_add_right_eq_sub,← map_sub]
      exact (c.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

def mul (f : Factor v F D) (g' : Factor v G E) :
    Factor v (fun z => F z * G z) (fun z => F z • E z + G z • D z) where
  read x := f.read x * g'.read x
  actual z := by rw [f.actual,g'.actual]
  smooth := f.smooth.mul g'.smooth
  derivative z := by
    have h := (f.derivative z).mul (g'.derivative z)
    rwa [f.actual,g'.actual] at h
  bound := by
    obtain ⟨a,ha,hh⟩ := f.bound
    obtain ⟨b,hb,hb'⟩ := g'.bound
    refine ⟨a*b+b*a,by positivity,fun z => ⟨?_,?_,?_⟩⟩
    · rw [norm_mul]
      exact (mul_le_mul (hh z).1 (hb' z).1 (norm_nonneg _) ha).trans
        (le_add_of_nonneg_right (mul_nonneg hb ha))
    · have hmul (c : ℂ) (d : Operator →L[ℝ] ℂ) : ‖c • d‖ ≤ ‖c‖*‖d‖ := by
        apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        intro x
        rw [ContinuousLinearMap.smul_apply,smul_eq_mul,norm_mul,mul_assoc]
        exact mul_le_mul_of_nonneg_left (d.le_opNorm _) (norm_nonneg _)
      refine (norm_add_le (F z • E z) (G z • D z)).trans ?_
      refine (add_le_add (hmul (F z) (E z)) (hmul (G z) (D z))).trans ?_
      exact add_le_add (mul_le_mul (hh z).1 (hb' z).2.1 (norm_nonneg (E z)) ha)
        (mul_le_mul (hb' z).1 (hh z).2.1 (norm_nonneg (D z)) hb)
    · intro x
      rw [show F z*G z-F x*G x = F z*(G z-G x)+G x*(F z-F x) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,add_mul,mul_assoc,mul_assoc b]
      exact add_le_add (mul_le_mul (hh z).1 ((hb' z).2.2 x) (norm_nonneg _) ha)
        (mul_le_mul (hb' x).1 ((hh z).2.2 x) (norm_nonneg _) hb)

theorem vanishes (f : Factor v F D) (ht : d.Transports v) :
    Integrable (fun z => D z (sandwich (v z) (U z))) ν₀ ∧
      (∫ z, D z (sandwich (v z) (U z)) ∂ν₀) = 0 := by
  obtain ⟨L,hL,hb⟩ := f.bound
  let R z := D z (sandwich (v z) (U z))
  have hr (c : ℂ →L[ℝ] ℝ) :
      Integrable (fun z => c (R z)) ν₀ ∧ (∫ z, c (R z) ∂ν₀) = 0 := by
    refine ht.vanish (K:=‖c‖*L) (D:=fun z => c.comp (D z)) (F:=fun z => c (F z))
      ⟨c ∘ f.read,fun z => congrArg c (f.actual z),
        fun z => (c.contDiff.comp f.smooth).contDiffAt,
        fun z => c.hasFDerivAt.comp (v z) (f.derivative z),?_,?_⟩ ?_
    · exact ⟨‖c‖*L,fun z => (c.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hb z).1 (norm_nonneg _))⟩
    · refine ⟨⟨‖c‖*L,mul_nonneg (norm_nonneg _) hL⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
      rintro _ ⟨z,rfl⟩ _ ⟨x,rfl⟩
      simp only [Function.comp_apply,f.actual,dist_eq_norm,← map_sub,NNReal.coe_mk]
      exact (c.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ((hb z).2.2 x)
        (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
    · exact fun z => (c.opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left (hb z).2.1 (norm_nonneg _))
  obtain ⟨h₁,h₂⟩ := hr (@RCLike.reCLM ℂ _)
  obtain ⟨h₃,h₄⟩ := hr (@RCLike.imCLM ℂ _)
  have he : Integrable R ν₀ := Integrable.re_im_iff.mp ⟨h₁,h₃⟩
  refine ⟨he,?_⟩
  exact Complex.ext ((integral_re he).symm.trans h₂) ((integral_im he).symm.trans h₄)

end Factor

end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
