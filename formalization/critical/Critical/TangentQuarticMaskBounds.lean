import Critical.TangentQuarticMask
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance slotQuarticMaskBoundsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance slotQuarticMaskBoundsProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}




open Reset Method.MeanPath

theorem poly_inv (h : 0 < b) (C : ℝ) (n : ℕ) :
    ∀ᶠ M : ℝ in atTop, C * Real.exp (-b*M) ≤ 1/M^n := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_poly h n C] with M hm he
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by positivity),one_mul]
  exact he

theorem mask_budget_large (q : Plan β) (C : ℝ) :
    ∀ᶠ M : ℝ in atTop, (C+M+3)*Real.sqrt M ≤ M^8 ∧
      ∀ {m : Method q.setup} {a : Course (Space Ω) m}, a.N = M →
        a.r.k*(2*(M+3)+1)^4*Real.exp (-(β/2)*M) ≤ 1/M^11 := by
  let X := |q.setup.loss.K| *9^4
  filter_upwards [eventually_ge_atTop (10:ℝ),eventually_ge_atTop C,
    eventually_poly (half_pos q.beta) 16 X] with M hm hc he
  have hh : 1 ≤ M := by linarith
  have hM : 0 < M := by linarith
  refine ⟨?_,?_⟩
  · have hs : Real.sqrt M ≤ M := Real.sqrt_le_iff.mpr ⟨hM.le,by nlinarith⟩
    calc
      _ ≤ 3*M*M := by
        exact mul_le_mul (by linarith) hs (Real.sqrt_nonneg _) (by positivity)
      _ ≤ M*M*M := by gcongr; linarith
      _ ≤ M^8 := by rw [←sq,←pow_succ]; exact pow_le_pow_right₀ hh (by norm_num)
  intro m a hN
  have hu : (a.r.k:ℝ) ≤ |q.setup.loss.K| *M := by
    refine a.r.count.trans ?_
    rw [hN]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hM.le
  have ht : 2*(M+3)+1 ≤ 9*M := by linarith
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _)
    (by positivity),one_mul]
  refine le_trans ?_ he
  calc
    _ ≤ |q.setup.loss.K| *M*(9*M)^4*M^11 := by gcongr
    _ = _ := by unfold X; ring

theorem quiet_cell (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (o : Optic (Space Ω) β)
    (hσ : 0 < σ) (prof : m.Profiles) (hl : 0 ≤ L+1) (hb : 0 < B) :
    ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m} {t : ℝ} {i j : ℕ},
      a.i.length = M → AdmissibleRecord W₀ φ q m L B J a → j ≤ a.r.k →
      priorSafe a P j → a.τ ≤ quarterTime t i → ∀ x : UnitTorus,
      ∃ E, Reads W₀ φ a x (M^8*stepRadius t i) E ∧ (supply P).real E ≤ 1/M^11 ∧
        ∀ z ∉ E, ∀ y, dist y x ≤ stepRadius t i →
          Quiet a W₀ (ticks a) j (stepRadius t i) o.κ (M^(-1/2+σ)) z y := by
  obtain ⟨D,hd,hs⟩ := sites W₀ φ m prof hl hb
  filter_upwards [hs,mask_budget_large (Ω:=Ω) q D,eventually_ge_atTop (1:ℝ),
    poly_inv (div_pos o.hk (by norm_num : (0:ℝ)<3)) 1 1] with M h₀ h₁ hM h₂
  rw [one_mul,pow_one] at h₂
  intro a t i j hma ha hj hp hi x
  have hv := (scales ha).1.trans hma
  obtain ⟨E,he,hp',h⟩ := mask_cell ha hj hp (zero_lt_one.trans_le hM) hd
    (h₀ hv ha.origin) t i x
  rw [hma] at hp'
  exact ⟨E,he.mono (mul_le_mul_of_nonneg_right h₁.1 (step_pos _ _).le),
    hp'.trans (h₁.2 hv),fun z hz y hy => quiet_flag hM hσ o.hk h₂ hi (h _ hz _ hy)⟩


end Critical.Shield.Spatial.Quartic
