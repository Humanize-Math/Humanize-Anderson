import Critical.SpatialRestartFourthEstimate

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highTaylorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


/-- Remainder for the spatial sixteenth moment at a complex tangent. -/
def remainder16 (x y : ℂ) :=
  ‖x‖^16 - ‖y‖^16 - 16*‖y‖^14*((x-y)*conj y).re

private def sum16 (a b : ℝ) :=
  a^6 + 2*a^5*b + 3*a^4*b^2 + 4*a^3*b^3 + 5*a^2*b^4 + 6*a*b^5 + 7*b^6

private theorem remainder16_expand (x y : ℂ) :
    remainder16 x y = (‖x‖^2-‖y‖^2)^2*sum16 (‖x‖^2) (‖y‖^2) +
      8*(‖y‖^2)^7*‖x-y‖^2 := by
  have hh := Complex.normSq_add (x-y) y
  simp only [sub_add_cancel,Complex.normSq_eq_norm_sq] at hh
  unfold remainder16 sum16
  linear_combination 8*‖y‖^14*hh

private theorem sum16_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^6 ≤ sum16 a b := by
  unfold sum16
  iterate 6 refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  exact le_rfl

theorem remainder16_lower (x y : ℂ) : ‖x-y‖^16 ≤ 65536*remainder16 x y := by
  have he := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
  have hd : ‖x-y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
    linarith only [he,sq_nonneg (‖x‖-‖y‖)]
  have hu := mul_le_mul_of_nonneg_left (sum16_lower (sq_nonneg ‖x‖) (sq_nonneg ‖y‖))
    (sq_nonneg (‖x‖^2-‖y‖^2))
  rw [remainder16_expand]
  rcases le_total (‖x‖^2) (2*‖y‖^2) with h | h
  · have hl := pow_le_pow_left₀ (sq_nonneg ‖x-y‖)
      (by linarith only [hd,h] : ‖x-y‖^2 ≤ 6*‖y‖^2) 7
    have hg := mul_le_mul_of_nonneg_right hl (sq_nonneg ‖x-y‖)
    linarith only [hg,hu,show 0 ≤ (‖x‖^2-‖y‖^2)^2*(‖x‖^2)^6 by positivity,
      show 0 ≤ (‖y‖^2)^7*‖x-y‖^2 by positivity]
  have hl := pow_le_pow_left₀ (sq_nonneg ‖x-y‖)
    (by linarith only [hd,h] : ‖x-y‖^2 ≤ 3*‖x‖^2) 8
  have hv := pow_le_pow_left₀ (sq_nonneg ‖x‖)
    (by linarith only [h] : ‖x‖^2 ≤ 2*(‖x‖^2-‖y‖^2)) 2
  have hg := mul_le_mul_of_nonneg_right hv (show 0 ≤ (‖x‖^2)^6 by positivity)
  linarith only [hl,hg,hu,show 0 ≤ ‖x‖^16 by positivity,
    show 0 ≤ (‖y‖^2)^7*‖x-y‖^2 by positivity]

private theorem sum16_upper {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : a ≤ c) (h₂ : b ≤ c) : sum16 a b ≤ 28*c^6 := by
  have hc : 0 ≤ c := ha.trans h₁
  calc
    sum16 a b ≤ sum16 c c := by unfold sum16; gcongr
    _ = _ := by unfold sum16; ring

theorem remainder16_upper (x y : ℂ) (hε : 0 ≤ ε) :
    ε^7*remainder16 x y ≤
      (120*ε^8)*(‖x‖^16 + ‖y‖^16) + 120*‖x-y‖^16 := by
  let c := max (‖x‖^2) (‖y‖^2)
  have hc : 0 ≤ c := by unfold c; positivity
  have hx : ‖x‖^2 ≤ c := le_max_left _ _
  have hy : ‖y‖^2 ≤ c := le_max_right _ _
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le x y) 2
  rw [sq_abs] at h₁
  have h₂ : (‖x‖+‖y‖)^2 ≤ 4*c := by
    linarith only [sq_nonneg (‖x‖-‖y‖),hx,hy]
  have h₃ : (‖x‖^2-‖y‖^2)^2 ≤ ‖x-y‖^2*(4*c) := by
    rw [sq_sub_sq, mul_pow, mul_comm]
    exact mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)
  have h₄ := sum16_upper (sq_nonneg _) (sq_nonneg _) hx hy
  have hu : remainder16 x y ≤ 120*c^7*‖x-y‖^2 := by
    rw [remainder16_expand]
    calc
      _ ≤ (‖x-y‖^2*(4*c))*(28*c^6) + 8*c^7*‖x-y‖^2 := by
        have hn := (show 0 ≤ (‖x‖^2)^6 by positivity).trans
          (sum16_lower (sq_nonneg ‖x‖) (sq_nonneg ‖y‖))
        gcongr
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left hu (pow_nonneg hε 7)).trans ?_
  rcases le_total (‖x-y‖^2) (ε*c) with h | h
  · have hh : c^8 ≤ ‖x‖^16+‖y‖^16 := by
      unfold c
      rcases le_total (‖x‖^2) (‖y‖^2) with h' | h'
      · rw [max_eq_right h']
        linarith only [show 0 ≤ ‖x‖^16 by positivity]
      rw [max_eq_left h']
      linarith only [show 0 ≤ ‖y‖^16 by positivity]
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ ε^7*c^7 by positivity),
      mul_le_mul_of_nonneg_left hh (show 0 ≤ ε^8 by positivity),
      show 0 ≤ ‖x-y‖^16 by positivity]
  have h' := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (show 0 ≤ ε*c by positivity) h 7) (sq_nonneg ‖x-y‖)
  linarith only [h',show 0 ≤ 120*ε^8*(‖x‖^16+‖y‖^16) by positivity]

@[fun_prop] theorem continuous_remainder16 {X : Type*} [TopologicalSpace X] {u v : X → ℂ}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => remainder16 (u x) (v x)) := by
  simp_rw [remainder16_expand]
  unfold sum16
  fun_prop

end Critical.Shield.Spatial.Quartic
