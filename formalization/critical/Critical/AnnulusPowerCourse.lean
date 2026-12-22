import Critical.SpatialRestartFourthCourse
import Critical.AnnulusPowerArrival

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highCourseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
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




theorem course16 (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (o : Optic (Space Ω) β) (q : Plan β) (C K ξ : ℝ)
    {D χ : ℝ} (hD : 0 < D) (hχ : 0 < χ) :
    ∃ σ b : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < b ∧ ∀ H : ℝ,
      ∀ᶠ M : ℝ in atTop, ∀ {m : Method q.setup} {a : Course (Space Ω) m}
      {j : ℕ} {t : ℝ} {G : KineticMatrix} {hG : matrixCube G (1/8)} {z : Space Ω},
      Channel a W₀ j (Real.exp t) M hG →
      a.i.length = M → Real.exp (-3*M) ≤ a.τ → t ≤ -(β/2)*M →
      Bare a z K → ∀ v : UnitTorusDomain, ‖v.val‖ ≤ C*Real.exp t^2 → ‖(a.pre j).A z v‖ ≤ C →
      (∀ n, (∀ i ≤ n, a.τ ≤ stage t i) →
        Growth (bare o hG v t) (extra o a j t z v) n b H) →
      (∀ n, (∀ i ≤ n, a.τ ≤ stage t i) →
        Prices16 o t n (age16 M)
          (pairedPayment o a W₀ j t (gate16 M D σ) (gate16 M D 10) ξ z)
          (priceFactor o q ξ*gate16 M D σ) (M^(-8-σ/2))) →
      Mass16 v.val (M^χ * Real.exp t^4) := by
  obtain ⟨σ,b,hσ,hσ',hb,h⟩ := recurse16 o q C ξ W₀ hD (half_pos hχ)
  refine ⟨σ,b,hσ,hσ',hb,fun H => ?_⟩
  filter_upwards [h H,arrival16 (W₀:=W₀) o q C K hχ,leak_rate q] with M hm hx hl
  intro m a j t G hG z ha hM hτ ht hu v hv hv' hg hp
  obtain ⟨k,hk,h₁,h₂⟩ := final_index hτ ha.bottom
    (by linarith only [ha.small.unit,ha.pos])
  have hw := width_pos t k
  have hs : width t k ^ 2 ≤ 64*a.τ := by
    refine (pow_le_pow_left₀ hw.le h₂ 2).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt ((Real.exp_pos _).le.trans hτ)]
    norm_num
  have hL : ticks a = (⌊M⌋₊:ℝ) := by rw [ticks,hM]
  rw [←hL] at hl
  exact hx ha v hu hl.1 hv hv' (h₁ k le_rfl) hs
    (hm ha v hl.1 hl.2.2 hl.2.1 hv hv' h₁ ht hk (hp k h₁) (hg k h₁))

end Critical.Shield.Spatial.Quartic
