import Critical.SpatialHistory

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance TransitSparseBallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance TransitSparseBallProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


def pulsePrice (o : Optic Z β) (q : Plan β) (ξ A H M : ℝ) :=
  Real.exp (o.ξ*(1+2*Real.pi)) *
    (2*gain o ξ * (initialCost o A ξ * Real.exp (6*speed β*M+H*priceFactor o q ξ)))

theorem pulsePrice_nonneg (o : Optic Z β) (q : Plan β) (ξ H M : ℝ) (hA : 0 ≤ A) :
    0 ≤ pulsePrice o q ξ A H M :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg
    (mul_nonneg (by norm_num) (gain_nn o q.beta ξ))
    (mul_nonneg (initial_nn o q.beta hA ξ) (Real.exp_pos _).le))

theorem pulsePrice_small (o : Optic Z β) (q : Plan β) (ξ A H : ℝ) :
    ∀ᶠ M : ℝ in atTop, pulsePrice o q ξ A H M ≤ Real.exp (β*M/900) := by
  have hh := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop
    (by have := q.beta; positivity : 0 < β/9000))
  filter_upwards [hh.eventually (eventually_ge_atTop (pulsePrice o q ξ A H 0)),
    eventually_ge_atTop (0:ℝ)] with M h₁ h₂
  have he : pulsePrice o q ξ A H M = pulsePrice o q ξ A H 0 * Real.exp (6*speed β*M) := by
    unfold pulsePrice
    rw [mul_zero,zero_add,Real.exp_add]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_
  change Real.exp (β/9000*M)*_ ≤ _
  rw [← Real.exp_add,Real.exp_le_exp,speed]
  linarith only [mul_nonneg q.beta.le h₂]

/-- One spatial event works for all right hand sides and for every
intermediate ball radius. The exception set is chosen before the source. -/
theorem Channel.uniform_balls (h : Channel a W₀ j (Real.exp t) M hG)
    (p : Threshold o q ξ) (hM : a.i.length = M) (hm : Real.exp (-3*M) ≤ a.τ)
    (ht : Modest o q ξ H (ticks a)) (hi : 0 ≤ ξ) (hA : 0 ≤ A)
    (hh : Rare a W₀ j t (o.κ/6) o.γ p.d p.K H) :
    ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*M) ∧
      ∀ z ∉ E, ∀ u, Top (a.pre j) z u (Real.exp t) ξ A →
        ∀ τ, a.τ ≤ τ → τ ≤ Real.exp t ^ 2 → ∃ d : ℝ, Real.sqrt τ ≤ d ∧
        d ≤ 8*Real.sqrt τ ∧ RMS u d ((pulsePrice o q ξ A H M)^2) := by
  classical
  obtain ⟨E,hE,hp,he⟩ := hh
  rw [hM] at hp
  refine ⟨E,hE,hp,?_⟩
  intro z hz u top τ hτ hτ'
  obtain ⟨k,hk,h₁,h₂⟩ := final_index (hm.trans hτ) hτ'
    (by linarith only [h.small.unit,h.pos])
  have bound (i : ℕ) (hl : i ≤ k) := hτ.trans (h₁ i hl)
  have im := h.image o u hA (bound k le_rfl)
  have hq := price_nn o q ξ
  refine ⟨width t k,Real.sqrt_le_sqrt ((h₁ k le_rfl).trans
    (le_mul_of_one_le_left (stage_pos t k).le (by norm_num))),h₂,?_⟩
  unfold pulsePrice
  apply W_rms im.small.pos im.small.unit o.hi.le
  refine (regain h top hi hA ht.1 im ?_).1
  have hs : 0 ≤ speed β := div_nonneg q.beta.le (by norm_num)
  have hd := dynamic h o top hi hA ht.1 p.positive p.unit bound
  refine fun x => (hd.bound hs hq (mul_nonneg (spill_nn o q ξ) (leak_nn q (ticks a)))
    (initial_nn o q.beta hA ξ) p.far ?_ ht.2 x).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (initial_nn o q.beta hA ξ))
  · intro y
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (he z hz k y)) hq
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi'
    obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hi'
    exact Finset.mem_filter.mpr ⟨hb,witnessed p (bound (i+1) (Finset.mem_range.mp hb)) ha⟩
  · linarith only [mul_le_mul_of_nonneg_left hk hs]


end Critical.Shield.Spatial
