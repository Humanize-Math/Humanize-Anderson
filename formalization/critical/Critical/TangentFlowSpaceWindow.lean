import Critical.TangentFlowSpaceDecay


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance ovSpaceWindowProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent.Even
variable {N c θ : ℝ} {p : Ends} {X : (ℕ → Ω) → ℂ}

def zone (N d θ s : ℝ) :=
  d*(N^(θ/2) + Real.log N)*Real.sqrt s

theorem zone_small (hd : 0 ≤ d) :
    ∀ᶠ N in atTop, ∀ {θ s : ℝ}, θ ≤ 1 / 100000000 →
      zone N d θ s ≤ reach N * Real.sqrt s / 400 := by
  let δ : ℝ := 1/40000000
  have hp : 0 < δ/2 := by norm_num [δ]
  have he := (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.eventually
    (ge_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop (1:ℝ),he,
    (tendsto_rpow_atTop hp).eventually (eventually_ge_atTop (800*d))] with N hn hl hh θ s hθ
  have hu := zero_lt_one.trans_le hn
  have ht := Real.rpow_pos_of_pos hu (δ/2)
  have hk : Real.log N ≤ N^(δ/2) := (div_le_one ht).mp hl
  have hr : N^(θ/2) ≤ N^(δ/2) :=
    Real.rpow_le_rpow_of_exponent_le hn (by unfold δ;linarith only [hθ])
  unfold zone reach
  rw [← div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hx : N^(1/40000000:ℝ) = N^(δ/2)*N^(δ/2) := by
    rw [← Real.rpow_add hu,add_halves]
  rw [hx]
  linarith only [mul_le_mul_of_nonneg_right hh ht.le,
    mul_le_mul_of_nonneg_left hr hd,mul_le_mul_of_nonneg_left hk hd]

/-- Compact finite-region approximations need only be found beyond the
    deterministic support scale, whose coefficient need not be uniform in c,d. -/
structure Window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (X : (ℕ → Ω) → ℂ) (p : Ends) (N θ c d s A : ℝ) : Prop where
  entry : Bound ν₀ 4 X (A/2)
  long : ∀ R ≥ zone N d θ s, 2*R ≤ dist p.1 p.2 →
    Capped ν₀ 4 X (A * loss N c d s R)
  keep : ∀ R ≥ zone N d θ s, ∃ Y : (ℕ → Ω) → ℂ,
    Measurable[(rawInfo W (Metric.closedBall p.1 R)).space] Y ∧
    (∀ n : ℕ, MemLp Y n ν₀) ∧ Capped ν₀ 4 (X-Y) (A * loss N c d s R)

structure Covered (N θ c d : ℝ) : Prop where
  reach_large : 1 ≤ reach N
  zone_le : ∀ s, zone N d θ s ≤ reach N*Real.sqrt s/400
  decays : ∀ {s R : ℝ}, 0 < s → Real.exp (-(12*N)) ≤ s →
      reach N*Real.sqrt s/400 ≤ R → loss N c d s R ≤ share s (reach N) R / 4

theorem covered (hc : 0 < c) (hd : 0 ≤ d) :
    ∀ᶠ N in atTop, ∀ {θ : ℝ}, θ ≤ 1/100000000 → Covered N θ c d := by
  filter_upwards [reach_large.eventually (eventually_ge_atTop 1),zone_small hd,
    budget_loss hc hd] with N hr hz he θ hθ
  exact ⟨hr,fun _ => hz hθ,fun hs ht hR => he hs ht hR⟩

theorem Window.localEntry (h : Window W X p N θ c d s A)
    (hj : Covered N θ c d) (hs : 0 < s) (hu : s ≤ 1)
    (hl : Real.exp (-(12*N)) ≤ s) :
    LocalEntry W X p s (reach N) A := by
  have ha : 0 ≤ A := by linarith only [h.entry.pos]
  refine (Approximation.localEntry ⟨h.entry,?_,?_⟩ hs hu hj.reach_large)
  · intro R hR hx
    refine (h.long R ((hj.zone_le _).trans hR) hx).mono
      (mul_le_mul_of_nonneg_left ((hj.decays hs hl hR).trans ?_) ha)
    linarith only [share_pos s (reach N) R]
  intro R hR
  obtain ⟨Y,hy,hy',hk⟩ := h.keep R ((hj.zone_le _).trans hR)
  refine ⟨Y,hy,hy',hk.mono ?_⟩
  rw [mul_div_assoc A]
  exact mul_le_mul_of_nonneg_left (hj.decays hs hl hR) ha

end Warm

end Critical.Tangent.Cubic
