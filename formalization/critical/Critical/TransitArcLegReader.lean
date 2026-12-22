import Critical.TransitArcLegFull

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegReaderSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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


structure KernelReader (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (Q : (ℕ → Ω) → Op) where
  T : localNoise univ → Op
  read : StronglyMeasurable T
  law : ∀ᵐ z ∂μ₀, T (rawRead W univ z) = Q z
  strong : StronglyMeasurable Q
  integrable : Integrable Q μ₀

namespace KernelReader

variable (q : KernelReader W Q)

def fromBound (ht : StronglyMeasurable T) (he : ∀ᵐ z ∂μ₀, T (rawRead W univ z) = Q z)
    (hm : StronglyMeasurable Q) (hK : ∀ᵐ z ∂μ₀, ‖Q z‖ ≤ K) :
    KernelReader W Q :=
  ⟨T, ht, he, hm, (integrable_const K).mono' hm.aestronglyMeasurable hK⟩

def post (q : KernelReader W Q) (f : Op → Op) (hf : Continuous f)
    (hi : Integrable (fun z => f (Q z)) μ₀) :
    KernelReader W (fun z => f (Q z)) where
  T := f ∘ q.T
  read := hf.comp_stronglyMeasurable q.read
  law := q.law.mono fun _ he => congrArg f he
  strong := hf.comp_stronglyMeasurable q.strong
  integrable := hi

def subConst (q : KernelReader W Q) (R : Op) :
    KernelReader W (fun z => Q z - R) :=
  q.post (· - R) (continuous_id.sub continuous_const)
    (q.integrable.sub (integrable_const R))

def scaleBy (q : KernelReader W Q) (c : ℂ) :
    KernelReader W (fun z => c • Q z) :=
  q.post (c • ·) (continuous_const.smul continuous_id) (q.integrable.smul c)

def left (q : KernelReader W Q) (J : Op) :
    KernelReader W (fun z => J * Q z) :=
  q.post (J * ·) (continuous_const.mul continuous_id)
    ((q.integrable.norm.const_mul ‖J‖).mono'
      ((show Continuous (fun X : Op => J * X) from continuous_const.mul continuous_id
        ).comp_stronglyMeasurable q.strong).aestronglyMeasurable
      (.of_forall fun z => norm_mul_le J (Q z)))

def right (q : KernelReader W Q) (J : Op) :
    KernelReader W (fun z => Q z * J) :=
  q.post (· * J) (continuous_id.mul continuous_const)
    ((q.integrable.norm.mul_const ‖J‖).mono'
      ((show Continuous (fun X : Op => X * J) from continuous_id.mul continuous_const
        ).comp_stronglyMeasurable q.strong).aestronglyMeasurable
      (.of_forall fun z => norm_mul_le (Q z) J))

def error (q : KernelReader W Q) (h : MeasurableSet S) (v : (ℕ → Ω) × (ℕ → Ω)) :=
  Q v.1 - refreshed W h q.T v

theorem error_strong (q : KernelReader W Q) (h : MeasurableSet S) :
    StronglyMeasurable (q.error h) :=
  (q.strong.comp_measurable measurable_fst).sub
    ((q.read.comp_measurable (joined_meas h)).comp_measurable
      ((rawRead_measurable W S).prodMap (rawRead_measurable W Sᶜ)))

end KernelReader
end Critical.LinearFlow.Meter
