import Critical.AnnulusPowerSlope

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highRatioFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




def fade16 (l : ℕ) := (7/8:ℝ)^l

theorem fade16_nn (l : ℕ) : 0 ≤ fade16 l := by unfold fade16; positivity

theorem fade16_sum (n : ℕ) : ∑ i ∈ Finset.range n, fade16 i ≤ 8 := by
  unfold fade16
  rw [geom_sum_eq (by norm_num : (7/8:ℝ) ≠ 1)]
  rw [div_le_iff_of_neg (by norm_num : (7/8:ℝ)-1 < 0)]
  linarith only [show 0 ≤ (7/8:ℝ)^n by positivity]

theorem width16_ratio (t : ℝ) (i l : ℕ) :
    width t (i+l)^2 = width t i ^2 * (1/4:ℝ)^l := by
  simp only [width_sq,stage,pow_add,one_div,inv_pow]
  ring

theorem width16_short (t : ℝ) (i l : ℕ) :
    width t (i+l)^4 ≤ 16 * Real.exp t ^4 * fade16 l ^16 := by
  have hw := width_le t i
  have hh : width t (i+l)^4 = width t i ^4 * ((1/4:ℝ)^2)^l := by
    have := congrArg (fun r : ℝ => r^2) (width16_ratio t i l)
    rw [pow_right_comm (1/4:ℝ) 2 l]
    simpa only [mul_pow,←pow_mul] using this
  rw [hh]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact (pow_le_pow_left₀ (width_pos _ _).le hw 4).trans_eq (by ring)
  · unfold fade16
    rw [pow_right_comm (7/8:ℝ) l 16]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem width16_local (t : ℝ) (i l : ℕ) (h : width t i ^2 ≤ 64*τ) :
    width t (i+l)^2 ≤ 64*τ*fade16 l := by
  have ht := (sq_nonneg _).trans h
  rw [width16_ratio]
  unfold fade16
  exact mul_le_mul h (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) ht

def ripple16 (o : Optic Z β) (C : ℝ) := 1 + 16 * (volumeFee o.ξ o.hi * C^16)

theorem ripple16_pos (o : Optic Z β) (C : ℝ) : 0 < ripple16 o C := by
  have := volumeFee_pos o.ξ o.hi
  unfold ripple16
  positivity

theorem ripple16_bound (o : Optic Z β) (hl : Small (width t (i+l)))
    (hu : ‖u‖ ≤ C) {H : ℝ} (hY : 0 ≤ H) (hY' : Real.exp t ^4 ≤ H^16) :
    cost16 (width t (i+l)) o.ξ u ≤ ripple16 o C * (fade16 l * H) := by
  have h := fade16_nn l
  have := volumeFee_pos o.ξ o.hi
  refine power16_linear (by positivity : 0 ≤ 16 * (volumeFee o.ξ o.hi * C^16))
    (mul_nonneg h hY) ((domain_fee16 hl o.hi le_rfl hu).trans ?_)
  refine (mul_le_mul_of_nonneg_left ((width16_short t i l).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hY' (by norm_num : (0:ℝ) ≤ 16)) (by positivity)))
      (by positivity : 0 ≤ volumeFee o.ξ o.hi * C^16)).trans_eq (by ring)

end Critical.Shield.Spatial.Quartic
