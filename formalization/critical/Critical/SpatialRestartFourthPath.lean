import Critical.SpatialRestartFourthSlope

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticPathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}


open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}


def Growth (U E : ℕ → UnitTorus → ℝ) (n : ℕ) (b H : ℝ) : Prop :=
  ∃ r : UnitTorus → ℕ → ℝ, (∀ x i, 0 ≤ r x i) ∧ (∀ x, ∑ i ∈ Finset.range n, r x i ≤ H) ∧
  ∀ i < n, 1 ≤ i → ∀ x, U (i+1) x ≤ Real.exp (b+r x i)*U i x + E i x

theorem payment_price (o : Optic (Space Ω) β) (h : Channel a W₀ j (Real.exp t) M hG)
    (hd : 0 < d) (hu : d ≤ 1) (ξ : ℝ) (z : Space Ω) (i : ℕ) (x : UnitTorus) :
    0 ≤ payment o a W₀ j t d ξ z i x ∧
    payment o a W₀ j t d ξ z i x ≤ Real.exp (priceFactor o q ξ) - 1 := by
  obtain ⟨h₁,h₂,_⟩ := multi h o (step_small h i) hd hu z x
  have hc := price_nn o q ξ
  exact ⟨mul_nonneg hc h₁.le,(mul_le_of_le_one_right hc h₂).trans
    (le_sub_iff_add_le.mpr (Real.add_one_le_exp _))⟩

theorem bare_growth {b H R : ℝ} (o : Optic (Space Ω) β)
    (h : Channel a W₀ j (Real.exp t) M hG) (v : UnitTorusDomain)
    (hb : 0 ≤ b) (hd : 0 < d) (hu : d ≤ 1)
    (hr : Real.exp (-R)*(Real.exp (priceFactor o q ξ)-1) ≤ Real.exp b-1)
    (hl : ∀ i ≤ n, a.τ ≤ stage t i)
    (hs : ∀ x, ((red n (slope o t) (payment o a W₀ j t d ξ z) b R x).card:ℝ) ≤ H) :
    Growth (bare o hG v t) (extra o a j t z v) n b (H*priceFactor o q ξ) := by
  refine ⟨fine (slope o t) (payment o a W₀ j t d ξ z) b R (priceFactor o q ξ),
    fine_nn _ _ _ _ (price_nn _ _ _),?_,?_⟩
  · intro x
    rw [sum_fine]
    exact mul_le_mul_of_nonneg_right (hs x) (price_nn _ _ _)
  intro i hi hi' x
  unfold bare
  rw [slope_double]
  have hp := payment_price o h hd hu ξ z i
  exact envelope_suffix (slope_pos _ _ _).le (finite_read _ _ _ _) (fun y => (hp y).1)
    (price_shift (a := slope o t) (p := payment o a W₀ j t d ξ z)
      (slope_pos _ _ _).le hb hp hr x)
    (pointwise o h z v i hi' (hl _ hi) hd hu ξ)
    (extra_move o h z v i x) (extra_nn _ _ _ _ _ _ _ _)

end Critical.Shield.Spatial.Quartic
