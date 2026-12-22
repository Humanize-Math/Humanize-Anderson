import Critical.SpatialRestartFourthRegime

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticCourseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {H σ : ℝ}

theorem close_cost {X w c f L : ℝ} (hc : 0 ≤ c) (hX : X ≤ f*w^4)
    (h : c*(1+f) ≤ L) : c*(w^4+X) ≤ L*(w^2)^2 := by
  refine (mul_le_mul_of_nonneg_left (add_le_add (le_refl (w^4)) hX) hc).trans ?_
  exact (le_of_eq (by ring : c*(w^4+f*w^4) = c*(1+f)*(w^2)^2)).trans
    (mul_le_mul_of_nonneg_right h (sq_nonneg _))

theorem course_power (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (o : Optic (Space Ω) β) (q : Plan β) (C H K ξ : ℝ)
    (hσ : 0 < σ) (hu : σ ≤ 1/100) (he : 8*σ < ε) (hD : 1 ≤ D) :
    ∀ᶠ M : ℝ in atTop, ∀ {m : Method q.setup} {a : Course (Space Ω) m}
      {j : ℕ} {t : ℝ} {G : KineticMatrix} {hG : matrixCube G (1/8)} {z : Space Ω},
      Channel a W₀ j (Real.exp t) M hG →
      a.i.length = M → Real.exp (-3*M) ≤ a.τ → t ≤ -(β/2)*M →
      Bare a z K → ∀ v : UnitTorusDomain, ‖v.val‖ ≤ C*Real.exp t^2 → ‖(a.pre j).A z v‖ ≤ C →
      (∀ n, (∀ i ≤ n, a.τ ≤ stage t i) →
        Growth (bare o hG v t) (extra o a j t z v) n (σ/(2*D)) H) →
      (∀ n, (∀ i ≤ n, a.τ ≤ stage t i) →
        Prices o t n ⌈D*Real.log M⌉₊ (payment o a W₀ j t (M^(-1/2+σ)) ξ z) (M^(-2+5*σ))) →
      Fourth.Cost v.val (Real.exp (M^ε) * (Real.exp t^2)^2) := by
  obtain ⟨c,hc,h⟩ := layer_balance W₀ o q C ξ
  have hb := fixedCost_nn o q C K
  filter_upwards [regime q hσ hu he hD H hc hb] with M hm
  intro m a j t G hG z ha hM hτ ht b v hv hv' hg hp
  obtain ⟨k,hk,h₁,h₂⟩ := final_index hτ ha.bottom
    (by linarith only [ha.small.unit,ha.pos])
  have hw := width_pos t k
  have hs : width t k ^ 2 ≤ 64*a.τ := by
    refine (pow_le_pow_left₀ hw.le h₂ 2).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt ((Real.exp_pos _).le.trans hτ)]
    norm_num
  have hL : ticks a = (⌊M⌋₊:ℝ) := by rw [ticks,hM]
  have hδ : loss q (ticks a) ≤ 1/2 := by rw [hL]; exact hm.lossSmall
  have hl : leak q (ticks a) ≤ 1 := by rw [hL]; exact hm.leakSmall
  have hm' := zero_lt_one.trans_le hm.small
  have hd := zero_lt_one.trans_le hD
  have hy := h ha v hδ hl hv hv' h₁ (hg k h₁) (by positivity) hm.depth hm.exponent
    (by positivity) hm.threshold (by positivity) (hp k h₁) (by positivity) hm.bound (hm.heat ht)
    (by rw [hL]; exact hm.rate)
  obtain ⟨hn,_,hn'⟩ := micro_height hm.small
  have hf := last_power o ha v b hδ hv hv' (h₁ k le_rfl) hs hn (hn'.trans hτ)
  exact hf.mono (close_cost (mul_nonneg hb (by positivity)) hy (hm.total k hk))

end Critical.Shield.Spatial.Quartic
