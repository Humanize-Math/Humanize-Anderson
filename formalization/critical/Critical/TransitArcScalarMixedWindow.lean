import Critical.TransitArcScalarLongEntry
import Critical.TangentFlowSpaceWindow


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovMixedWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance ovMixedWindowProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

structure MixedWindow (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (X : (ℕ → Ω) → ℂ) (k : ℕ) (p : Ends) (N θ c d s A : ℝ) : Prop where
  entry : Bound ν₀ k X (A/2)
  long : ∀ R ≥ zone N d θ s, 2*R ≤ dist p.1 p.2 →
    Capped ν₀ k X (A * loss N c d s R)
  keep : ∀ R ≥ zone N d θ s, ∃ Y : (ℕ → Ω) → ℂ,
    Measurable[(rawInfo W (Metric.closedBall p.1 R)).space] Y ∧
    (∀ n : ℕ, MemLp Y n ν₀) ∧ Capped ν₀ k (X-Y) (A * loss N c d s R)

structure DeepCover (N θ c d : ℝ) : Prop where
  reach_large : 1 ≤ reach N
  zone_le : ∀ s, zone N d θ s ≤ reach N*Real.sqrt s/400
  decays : ∀ {s R : ℝ}, 0 < s → Real.exp (-(12*N)) ≤ s →
      reach N*Real.sqrt s/400 ≤ R → loss N c d s R ≤ longShare s (reach N) R / 4

theorem deep_cover (hc : 0 < c) (hd : 0 ≤ d) :
    ∀ᶠ N in atTop, ∀ {θ : ℝ}, θ ≤ 1/100000000 → DeepCover N θ c d := by
  filter_upwards [reach_large.eventually (eventually_ge_atTop 1),zone_small hd,
    long_budget_loss hc hd] with N hr hz he θ hθ
  exact ⟨hr,fun _ => hz hθ,fun hs ht hR => he hs ht hR⟩

theorem MixedWindow.localEntry {k : ℕ} (hk : 0 < k) (h : MixedWindow W X k p N θ c d s A)
    (hj : DeepCover N θ c d) (hs : 0 < s) (hu : s ≤ 1)
    (hl : Real.exp (-(12*N)) ≤ s) :
    LongEntry W X k p s (reach N) A := by
  have ha : 0 ≤ A := by linarith only [h.entry.pos]
  refine (LongApprox.localEntry ⟨h.entry,?_,?_⟩ hk hs hu hj.reach_large)
  · intro R hR hx
    refine (h.long R ((hj.zone_le _).trans hR) hx).mono
      (mul_le_mul_of_nonneg_left ((hj.decays hs hl hR).trans ?_) ha)
    linarith only [longShare_pos s (reach N) R]
  intro R hR
  obtain ⟨Y,hy,hy',hk⟩ := h.keep R ((hj.zone_le _).trans hR)
  refine ⟨Y,hy,hy',hk.mono ?_⟩
  rw [mul_div_assoc A]
  exact mul_le_mul_of_nonneg_left (hj.decays hs hl hR) ha

theorem Window.fourth (h : Window W X p N θ c d s A) :
    MixedWindow W X 4 p N θ c d s A := ⟨h.entry,h.long,h.keep⟩

end Warm

end Critical.Tangent.Cubic
