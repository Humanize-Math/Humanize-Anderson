import Critical.TransitArcLegReader
import Critical.FastProbe

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegMoveSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))
variable {f : Fin b.n → (ℕ → Ω) → E₀}

open RealAxis
variable {a₀ : HeatSymbol} {a L : Coordinates.Kinetic} {s η σ N Z : ℝ}
  {p : Seed.Cover (Real.sqrt t)} {d : Modes.Sample (ℕ → Ω)} {Q : (ℕ → Ω) → Op}

variable {i j : Fin b.n} {r : ℝ} {hr : 0 < r}

local notation "μ₂" => (Measure.prod μ₀ μ₀)

open Shield.Method
open scoped ScoreNoise
variable {S : Set UnitTorus}
local notation "vol₀" => (volume : Measure UnitTorus)

variable {T : localNoise univ → Op}


namespace KernelReader

variable {U : (ℕ → Ω) → Op} {x : Coordinates.Kinetic}

def sum (q : KernelReader W Q) (u : KernelReader W U) : KernelReader W (fun z => Q z + U z) :=
  ⟨fun v => q.T v + u.T v, q.read.add u.read,
    (q.law.and u.law).mono (fun _ hz => congrArg₂ (· + ·) hz.1 hz.2),
    q.strong.add u.strong,q.integrable.add u.integrable⟩

private theorem cost (P R S : Op) (h : ‖R‖ ≤ K) :
    ‖transport R S P‖ ≤ ((1+K*‖S‖)*‖P‖)*(1+‖S‖*K) := by
  have hk := (norm_nonneg _).trans h
  have h₁ : ‖1-R*S‖ ≤ 1+K*‖S‖ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
      ((norm_mul_le R S).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))))
  have h₂ : ‖1-S*R‖ ≤ 1+‖S‖*K :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
      ((norm_mul_le S R).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))))
  exact (norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)))
    h₂ (norm_nonneg _) (by positivity))

def through (q : KernelReader W Q) (r : KernelReader W U)
    (h : ∀ z, ‖U z‖ ≤ K) (S : Op) :
    KernelReader W (fun z => transport (U z) S (Q z)) := by
  let f (z : Op × Op) := transport z.1 S z.2
  have hf : Continuous f :=
    (((continuous_const.sub (continuous_fst.mul continuous_const)).mul continuous_snd).mul
      (continuous_const.sub (continuous_const.mul continuous_fst)))
  have hm : StronglyMeasurable (fun z => f (U z,Q z)) :=
    hf.comp_stronglyMeasurable (r.strong.prodMk q.strong)
  refine ⟨fun v => f (r.T v,q.T v),hf.comp_stronglyMeasurable (r.read.prodMk q.read),
    ?_,hm,?_⟩
  · filter_upwards [r.law,q.law] with z h₁ h₂
    rw [h₁,h₂]
  refine ((q.integrable.norm.const_mul (1+K*‖S‖)).mul_const (1+‖S‖*K)).mono'
    hm.aestronglyMeasurable (.of_forall fun z => cost (Q z) (U z) S (h z))

def move (q : KernelReader W Q) (r : KernelReader W (reaction d t x))
    (h : Secure d t x K) (a : Coordinates.Kinetic) :
    KernelReader W (moved d t a Q x) :=
  q.through r (fun z => (h.solve z).2) (screen t x - screen t a)

end KernelReader
end Critical.LinearFlow.Meter
