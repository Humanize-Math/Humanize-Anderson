import Critical.TangentFlowSpaceWindow


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceAcceptFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance ovSpaceAcceptProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {N c θ : ℝ} {U V D : Tap → Slot (ℕ → Ω)}

structure Openings (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (U : Tap → Slot (ℕ → Ω)) (N θ c d s g H A : ℝ) : Prop where
  ordinary : ∀ p : Ends, Window W (U (sample p)).value p N θ c d s (A*g/s^3)
  marked : ∀ p : Ends, Window W (U (sample p)).tangent p N θ c d s (A*H/s^3)

structure Interval (N θ c d s B : ℝ) : Prop where
  cost : Ledger N B
  range : Covered N θ c d
  short : s ≤ 1
  low : Real.exp (-(12*N)) ≤ s

variable (h : Interval N θ c d s B)
include h

theorem Interval.positive : 0 < s := (Real.exp_pos _).trans_le h.low

theorem Interval.area (hu : Openings W U N θ c d s g H A) :
    Area W U s (reach N) g H A :=
  fun p => ⟨(hu.ordinary p).localEntry h.range h.positive h.short h.low,
    (hu.marked p).localEntry h.range h.positive h.short h.low⟩

theorem Interval.valid (hu : Openings W U N θ c d s g H (reach N))
    (hg : 0 ≤ g) (hh : 0 ≤ H) : Valid ν₀ U s g H (allowanceScale N) := by
  have he := h.area hu
  exact ⟨_,_,_,h.cost.space h.positive h.short,h.cost.wide,h.cost.arc,he.strip,
    he.separated h.cost.wide h.positive h.cost.wide hg hh le_rfl⟩

theorem Interval.changed (hu : Openings W U N θ c d s g H (reach N))
    (hv : Openings W V N θ c d s g H (reach N))
    (hk : Openings W D N θ c d s g H (insertionRate N*g^2))
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hh : 0 ≤ H) : Changed ν₀ U V D s g H (grading N) := by
  have hi : 0 ≤ insertionRate N := by
    have := zero_le_one.trans h.cost.large
    unfold insertionRate
    positivity
  have ha := h.area hu
  have hb := h.area hv
  have hc := h.area hk
  exact ⟨_,_,_,_,h.cost.space h.positive h.short,h.cost.wide,hi,h.cost.jump,
    ha.strip,hb.strip,hc.strip,
    ha.split hb hc h.cost.wide h.positive hg hg' hh hi h.cost.wide le_rfl⟩

end Warm

end Critical.Tangent.Cubic
