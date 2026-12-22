import Critical.AnnulusPowerBounds

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highInitialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {o : Optic Z β} {r H d L J R A δ K T : ℝ} {F : ℕ → Field}
  {U E p : ℕ → UnitTorus → ℝ}

namespace Bounds16
variable (h : Bounds16 o F U E p t n k A B C R L δ)
local notation "T₀" => volumeFee o.ξ o.hi
local notation "D₀" => cum16 A B C (T₀) R L k
local notation "W₀" => Real.exp t
include h


theorem envelope_nn (i : ℕ) (x : UnitTorus) : 0 ≤ U i x :=
  (norm_nonneg _).trans (h.field _ _)

theorem tail_bound (hi : 1 ≤ i) (_hij : i ≤ j) (hj : j < n)
    (hw : width t i ≤ r) (l : ℕ) (hl : l ∈ Finset.Ico i (j+1)) :
    sixteen (E l)^16 ≤ B*allowance16 r δ (mass16 (F (j+1))) := by
  obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hl
  have hr := (width16_decrease hl).trans hw
  refine (h.tail l (by omega) (hi.trans hl)).trans
    (mul_le_mul_of_nonneg_left ?_ h.error)
  have he := h.monotone hh.le
  unfold allowance16
  have hs := width_pos t l
  exact add_le_add (pow_le_pow_left₀ hs.le hr _)
    (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ hs.le hr _) he) (by positivity))

theorem first_estimate (hi : 1 ≤ i) (hi' : i ≤ k+1) (hj : i < n) :
    mass16 (F (i+1)) ≤ (D₀)*base16 (W₀) δ 0 (mass16 (F (i+1))) := by
  obtain ⟨d,H,hd,hL,hg⟩ := h.growth
  have hh (x : UnitTorus) : ‖F (i+1) x‖ ≤ (p i x+1)*U i x + E i x := by
    have hl := h.change i hj hi x
    rw [diff,ContinuousMap.sub_apply] at hl
    have hn := norm_sub_norm_le (F (i+1) x) (F i x)
    linarith only [h.field i x,hl,hn]
  have hp (x : UnitTorus) : 0 ≤ p i x+1 ∧ p i x+1 ≤ A :=
    ⟨add_nonneg (h.price i x).1 zero_le_one,le_sub_iff_add_le.mp (h.price i x).2⟩
  have hw (y) : (∫ x, A^16*window (slope o t 1) x y) ≤ A^16*(T₀)*stepRadius t 1^4 := by
    have he : (fun x => window (slope o t 1) x y) = window (slope o t 1) y := by
      funext x
      unfold window
      rw [dist_comm]
    rw [integral_const_mul,he,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((window_mass o.hi).choose_spec.2 (step_pos t 1) y) (by positivity)
  have hv := hg.integrated16 hd (h.envelope_nn 1) h.extra h.cont le_rfl hi hj.le
    (show i-1 ≤ k by omega) hL h.cap h.limit hp hh h.smooth (slope_pos o t 1).le
    (step_pos t 1) (integrable_const (A^16)) (h.main 1 (hi.trans_lt hj))
    (fun x => pow_le_pow_left₀ (hp x).1 (hp x).2 16) hw
    (h.tail_bound le_rfl hi hj (le_of_sq_le_sq (upper_width t le_rfl) (Real.exp_pos _).le))
  rw [mul_assoc (65536*L^16*C)] at hv
  refine hv.trans (charge16 h.limit h.error h.smooth (volumeFee_pos _ _).le h.first
    h.loss h.small le_rfl (mass16_nn _) ?_ _ _)
  rw [zero_mul,add_zero]
  exact mul_le_mul_of_nonneg_left h.start (mul_nonneg (by positivity) (volumeFee_pos _ _).le)

end Bounds16

end Critical.Shield.Spatial.Quartic
