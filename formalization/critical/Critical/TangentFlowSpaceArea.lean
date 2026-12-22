import Critical.TangentFlowSpacePair


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceAreaFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance ovSpaceAreaProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {U V D : Tap → Slot (ℕ → Ω)} {J T : ℝ}

def Area (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (U : Tap → Slot (ℕ → Ω)) (s r g H A : ℝ) : Prop :=
  ∀ p : Ends, LocalPair W (U (sample p)) p s r g H A

theorem Area.strip (hu : Area W U s r g H A) : Strip ν₀ U s g H A :=
  fun p => (hu p).single

theorem Area.separated (hu : Area W U s r g H B)
    (hr : 1 ≤ r) (hs : 0 < s) (ha : 1 ≤ B) (hg : 0 ≤ g) (hh : 0 ≤ H)
    (hx : 104*B^4 ≤ A) : Separated ν₀ U s r A g H := by
  have hb := zero_le_one.trans ha
  have hp := one_le_pow₀ (n:=4) ha
  have h₁ : B ≤ A := by linarith only [hx,hp,le_self_pow₀ (n:=4) ha (by decide)]
  have he := pow_le_pow_right₀ ha (by decide : 2 ≤ 4)
  have hc := pow_le_pow_right₀ ha (by decide : 3 ≤ 4)
  have h₂ : 2*B*B ≤ A := by linarith only [hx,hp,he]
  have h₃ : 4*B*B ≤ A := by linarith only [hx,hp,he]
  have h₄ : 6*B*B*B ≤ A := by linarith only [hx,hp,hc]
  have h₅ : 18*B*B*B ≤ A := by linarith only [hx,hp,hc]
  have h₆ : 104*B*B*B*B ≤ A := by linarith only [hx]
  constructor
  · intro p
    refine ((hu p).value.mean.mono ?_).far hr
    gcongr
  · intro p
    refine ((hu p).mark.mean.mono ?_).far hr
    gcongr
  · intro p q
    refine (((hu p).ordinary₂ (hu q) hs hr).mono ?_).far hr
    gcongr
  · intro p q
    refine (((hu p).two (hu q) hs hr).mono ?_).far hr
    gcongr
  · intro p q z
    refine (((hu p).ordinary₃ (hu q) (hu z) hs hr).mono ?_).far hr
    gcongr
  · intro p q z
    refine (((hu p).three (hu q) (hu z) hs hr).mono ?_).far hr
    gcongr
  intro p q z w
  refine (((hu p).four (hu q) (hu z) (hu w) hs hr).mono ?_).far hr
  gcongr

theorem Area.split (hu : Area W U s r g H B) (hv : Area W V s r g H B)
    (hd : Area W D s r g H (J*g^2))
    (hr : 1 ≤ r) (hs : 0 < s) (hg : 0 ≤ g) (hg' : g ≤ 1) (hh : 0 ≤ H)
    (hj : 0 ≤ J) (hb : 1 ≤ B) (hx : 18*J*B^2 ≤ A) :
    Split ν₀ U V D s r A g H := by
  have hm := zero_le_one.trans hb
  have he : J ≤ A := by
    linarith only [hx,mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) hb) hj,hj]
  have hA := hj.trans he
  have hf : 4*J*B ≤ A := by
    linarith only [hx,mul_le_mul_of_nonneg_left (show B ≤ B^2 from
      le_self_pow₀ hb (by decide)) hj,mul_nonneg hj hm]
  have h₁ : J*g^2*H/s^3 ≤ A*g*H/s^3 := by
    have hu : g^2 ≤ g := by nlinarith only [mul_le_mul_of_nonneg_left hg' hg]
    gcongr
  have h₂ : 4*(J*g^2)*B*g*H/s^6 ≤ A*g^3*H/s^6 := by
    rw [show 4*(J*g^2)*B*g = 4*J*B*g^3 by ring]
    gcongr
  have h₃ : 18*(J*g^2)*B*B*g^2*H/s^9 ≤ A*g^3*H/s^9 := by
    rw [show 18*(J*g^2)*B*B*g^2 = 18*J*B^2*g^4 by ring]
    have hu : g^4 ≤ g^3 := pow_le_pow_of_le_one hg hg' (by decide)
    gcongr
  exact ⟨fun p => ((hd p).mark.mean.mono h₁).far hr,
    fun p q => (((hd p).two (hv q) hs hr).mono h₂).far hr,
    fun p q => (((hd p).two (hu q) hs hr).mono h₂).far hr,
    fun p q z => (((hd p).three (hv q) (hv z) hs hr).mono h₃).far hr,
    fun p q z => (((hd p).three (hu q) (hv z) hs hr).mono h₃).far hr,
    fun p q z => (((hd p).three (hu q) (hu z) hs hr).mono h₃).far hr⟩

end Warm

end Critical.Tangent.Cubic
