import Critical.TransitSparseBall
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance ArcGreenWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ArcGreenWindowProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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



theorem radius_window_steps {k : ℕ} (ht : τ ≤ stage t k) (hm : 1 ≤ M)
    (hu : Real.exp t^2 ≤ τ*M^20) : (k:ℝ) ≤ 3*(20*Real.log M) := by
  have he : Real.exp (k:ℝ) ≤ (4:ℝ)^k := by
    rw [← mul_one (k:ℝ),Real.exp_nat_mul]
    have hb : Real.exp (1/2) ≤ 2 := by
      have hx := Real.add_one_le_exp (-(1/2))
      rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at hx
      linarith
    have hh : Real.exp 1 ≤ 4 := by
      rw [show (1:ℝ) = 1/2+1/2 by norm_num,Real.exp_add]
      nlinarith only [hb,Real.exp_pos (1/2)]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hh k
  have hτ : 0 < τ := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hu)
    (by positivity : 0 ≤ M^20)
  have he' : Real.exp (k:ℝ) ≤ M^20 := by
    refine le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_left he hτ.le).trans ?_) hτ
    have hh := (le_div_iff₀ (by positivity : 0 < (4:ℝ)^k)).mp ht
    rw [two_mul,Real.exp_add,←sq] at hh
    exact hh.trans hu
  have hp := Real.log_nonneg hm
  have hl := Real.log_le_log (Real.exp_pos _) he'
  rw [Real.log_exp,Real.log_pow] at hl
  push_cast at hl
  linarith only [hl,hp]

open Classical in
/-- Retain the depth of the relevant window instead of summing through
the microscopic scale. The exceptional set is controlled separately. -/
theorem Channel.window_balls (h : Channel a W₀ j (Real.exp t) M hG)
    (p : Threshold o q ξ) (hm : Real.exp (-3*M) ≤ a.τ)
    (ht : Modest o q ξ H (ticks a)) (hi : 0 ≤ ξ) (hA : 0 ≤ A)
    (he : ∀ (k : ℕ) (x : UnitTorus),
      (((Finset.range k).filter (exception a W₀ j t (o.κ/6) o.γ p.d p.K z x)).card:ℝ) ≤ H)
    (top : Top (a.pre j) z u (Real.exp t) ξ A) (hτ : a.τ ≤ τ)
    (hτ' : τ ≤ Real.exp t ^ 2) {F : ℝ} (hF : 1 ≤ F) (hu : Real.exp t^2 ≤ τ*F^20) :
    ∃ d : ℝ, Real.sqrt τ ≤ d ∧ d ≤ 8*Real.sqrt τ ∧
      RMS u d ((pulsePrice o q ξ A H (20*Real.log F))^2) := by
  obtain ⟨k,_,h₁,h₂⟩ := final_index (hm.trans hτ) hτ'
    (by linarith only [h.small.unit,h.pos])
  have hk := radius_window_steps (h₁ k le_rfl) hF hu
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
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (he k y)) hq
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi'
    obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hi'
    exact Finset.mem_filter.mpr ⟨hb,witnessed p (bound (i+1) (Finset.mem_range.mp hb)) ha⟩
  · linarith only [mul_le_mul_of_nonneg_left hk hs]



end Critical.Shield.Spatial
