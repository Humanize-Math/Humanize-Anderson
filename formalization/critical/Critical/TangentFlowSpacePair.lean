import Critical.TangentFlowSpaceOutside


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpacePairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance ovSpacePairProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem Distant.inflate (h : Distant s r d A u) (k : ℝ) (hk : 1 ≤ k)
    (he : k*A = B) : Distant s r d B u := by
  intro hd
  have hp := h hd
  rw [← he,mul_assoc]
  exact hp.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hp) hk)

structure LocalPair (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (X : Slot (ℕ → Ω)) (p : Ends) (s r g H A : ℝ) : Prop where
  value : LocalEntry W X.value p s r (A*g/s^3)
  mark  : LocalEntry W X.tangent p s r (A*H/s^3)

namespace LocalPair
variable {X Y Z T : Slot (ℕ → Ω)} {p q z w : Ends} {D : ℝ}

theorem single (h : LocalPair W X p s r g H A) : Single ν₀ X s g H A :=
  ⟨h.value.cap,h.mark.cap⟩

theorem two (h0 : LocalPair W X p s r g H A)
    (h1 : LocalPair W Y q s r g H B)
    (hs : 0 < s) (hr : 1 ≤ r) :
    Distant s r (span₂ p q) (4*A*B*g*H/s^6) (d2 ν₀ X Y) := by
  refine ((LocalEntry.two h0.mark h1.value hs hr).add
      (LocalEntry.two h0.value h1.mark hs hr)).inflate 2 (by norm_num) (by ring)

theorem ordinary₂ (h0 : LocalPair W X p s r g H A)
    (h1 : LocalPair W Y q s r g H B)
    (hs : 0 < s) (hr : 1 ≤ r) :
    Distant s r (span₂ p q) (2*A*B*g^2/s^6)
      (pair ν₀ X.value Y.value) := by
  exact (LocalEntry.two h0.value h1.value hs hr).inflate 2 (by norm_num) (by ring)

theorem three (h0 : LocalPair W X p s r g H A)
    (h1 : LocalPair W Y q s r g H B)
    (h2 : LocalPair W Z z s r g H C)
    (hs : 0 < s) (hr : 1 ≤ r) :
    Distant s r (span₃ p q z) (18*A*B*C*g^2*H/s^9) (d3 ν₀ X Y Z) := by
  refine (((LocalEntry.three h0.mark h1.value h2.value hs hr).add
      (LocalEntry.three h0.value h1.mark h2.value hs hr)).add
      (LocalEntry.three h0.value h1.value h2.mark hs hr)).inflate 6 (by norm_num) (by ring)

theorem ordinary₃ (h0 : LocalPair W X p s r g H A)
    (h1 : LocalPair W Y q s r g H B)
    (h2 : LocalPair W Z z s r g H C)
    (hs : 0 < s) (hr : 1 ≤ r) :
    Distant s r (span₃ p q z) (6*A*B*C*g^3/s^9)
      (triple ν₀ X.value Y.value Z.value) := by
  exact (LocalEntry.three h0.value h1.value h2.value hs hr).inflate 6 (by norm_num) (by ring)

theorem four (h0 : LocalPair W X p s r g H A)
    (h1 : LocalPair W Y q s r g H B)
    (h2 : LocalPair W Z z s r g H C)
    (h3 : LocalPair W T w s r g H D)
    (hs : 0 < s) (hr : 1 ≤ r) :
    Distant s r (span₄ p q z w) (104*A*B*C*D*g^3*H/s^12) (d4 ν₀ X Y Z T) := by
  refine ((((LocalEntry.four h0.mark h1.value h2.value h3.value hs hr).add
      (LocalEntry.four h0.value h1.mark h2.value h3.value hs hr)).add
      (LocalEntry.four h0.value h1.value h2.mark h3.value hs hr)).add
      (LocalEntry.four h0.value h1.value h2.value h3.mark hs hr)).inflate 26 (by norm_num) (by ring)

end LocalPair

end Warm

end Critical.Tangent.Cubic
