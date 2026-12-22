import Critical.TangentFlowSpaceSingle


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceFarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance ovSpaceFarProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

/-- The spatial condition is required only after the large-distance
cutoff. Point moments will be used everywhere else. -/
def Far (s r d A : ℝ) (u : ℂ) : Prop :=
  r*Real.sqrt s ≤ d → ∃ D γ : ℝ, D ≤ A*Real.exp (γ*r-2) ∧ 2 ≤ γ*r ∧
    ‖u‖ ≤ D*Real.exp (-(γ*(d/Real.sqrt s))) + A*s^20

theorem Far.near (h : Far s r d A u) (hs : 0 < s) (hr : 1 ≤ r)
    (hu : ‖u‖ ≤ A) : Near s r d A u := by
  refine ⟨hu,fun hd => ?_⟩
  obtain ⟨D,γ,hD,hγ,hp⟩ := h hd
  exact (Near.combine hs hr hu (fun _ => hp) hD hγ).outer hd

def FarOne (s r A : ℝ) (F : Tap → ℂ) : Prop :=
  ∀ p : Ends, Far s r (dist p.1 p.2) (A/s^3) (F (sample p))

def FarTwo (s r A : ℝ) (F : Tap → Tap → ℂ) : Prop :=
  ∀ p q, Far s r (span₂ p q) (A/s^6) (F (sample p) (sample q))

def FarThree (s r A : ℝ) (F : Tap → Tap → Tap → ℂ) : Prop :=
  ∀ p q z, Far s r (span₃ p q z) (A/s^9) (F (sample p) (sample q) (sample z))

def FarFour (s r A : ℝ) (F : Tap → Tap → Tap → Tap → ℂ) : Prop :=
  ∀ p q z w, Far s r (span₄ p q z w) (A/s^12) (F (sample p) (sample q) (sample z) (sample w))


structure Separated (μ : Measure Ω) (U : Tap → Slot Ω) (s r A g H : ℝ) : Prop where
  first  : FarOne s r (A*g) (fun a => avg μ (U a).value)
  first' : FarOne s r (A*H) (fun a => avg μ (U a).tangent)
  second : FarTwo s r (A*g^2) (fun a b => pair μ (U a).value (U b).value)
  second' : FarTwo s r (A*g*H) (fun a b => d2 μ (U a) (U b))
  third : FarThree s r (A*g^3) (fun a b c => triple μ (U a).value (U b).value (U c).value)
  third' : FarThree s r (A*g^2*H) (fun a b c => d3 μ (U a) (U b) (U c))
  fourth' : FarFour s r (A*g^3*H) (fun a b c d => d4 μ (U a) (U b) (U c) (U d))


structure Split (μ : Measure Ω) (U V D : Tap → Slot Ω)
    (s r A g H : ℝ) : Prop where
  first' : FarOne s r (A*g*H) (fun a => avg μ (D a).tangent)
  pair₁ : FarTwo s r (A*g^3*H) (fun a b => d2 μ (D a) (V b))
  pair₂ : FarTwo s r (A*g^3*H) (fun a b => d2 μ (D a) (U b))
  term₁ : FarThree s r (A*g^3*H) (fun a b c => d3 μ (D a) (V b) (V c))
  term₂ : FarThree s r (A*g^3*H) (fun a b c => d3 μ (D a) (U b) (V c))
  term₃ : FarThree s r (A*g^3*H) (fun a b c => d3 μ (D a) (U b) (U c))


variable {U V D : Tap → Slot Ω} {J T : ℝ} [IsProbabilityMeasure μ]

theorem Separated.costs (h : Separated μ U s r A g H)
    (hr : 1 ≤ r) (hs : 0 < s) (ha : 1 ≤ B) (hg : 0 ≤ g) (hh : 0 ≤ H)
    (hu : Strip μ U s g H B) (hx : 104*B^4 ≤ A) :
    PointCosts μ U s r A g H := by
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
    refine (h.first p).near hs hr (((hu p).value.mean (by decide)).trans ?_)
    gcongr
  · intro p
    refine (h.first' p).near hs hr (((hu p).tangent.mean (by decide)).trans ?_)
    gcongr
  · intro p q
    refine (h.second p q).near hs hr (((hu p).ordinary₂ (hu q)).trans ?_)
    gcongr
  · intro p q
    refine (h.second' p q).near hs hr (((hu p).two (hu q)).trans ?_)
    gcongr
  · intro p q z
    refine (h.third p q z).near hs hr (((hu p).ordinary₃ (hu q) (hu z)).trans ?_)
    gcongr
  · intro p q z
    refine (h.third' p q z).near hs hr (((hu p).three (hu q) (hu z)).trans ?_)
    gcongr
  intro p q z w
  refine (h.fourth' p q z w).near hs hr (((hu p).four (hu q) (hu z) (hu w)).trans ?_)
  gcongr

theorem Split.costs (h : Split μ U V D s r A g H)
    (hr : 1 ≤ r) (hs : 0 < s) (hg : 0 ≤ g) (hg' : g ≤ 1) (hh : 0 ≤ H)
    (hu : Strip μ U s g H B) (hv : Strip μ V s g H B)
    (hd : Strip μ D s g H (J*g^2)) (hj : 0 ≤ J) (hb : 1 ≤ B)
    (hx : 18*J*B^2 ≤ A) :
    PointSwitch μ U V D s r A g H := by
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
  exact ⟨fun p => (h.first' p).near hs hr (((hd p).tangent.mean (by decide)).trans h₁),
    fun p q => (h.pair₁ p q).near hs hr (((hd p).two (hv q)).trans h₂),
    fun p q => (h.pair₂ p q).near hs hr (((hd p).two (hu q)).trans h₂),
    fun p q z => (h.term₁ p q z).near hs hr (((hd p).three (hv q) (hv z)).trans h₃),
    fun p q z => (h.term₂ p q z).near hs hr (((hd p).three (hu q) (hv z)).trans h₃),
    fun p q z => (h.term₃ p q z).near hs hr (((hd p).three (hu q) (hu z)).trans h₃)⟩

end Warm

end Critical.Tangent.Cubic
