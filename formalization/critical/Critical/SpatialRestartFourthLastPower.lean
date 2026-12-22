import Critical.SpatialRestartFourthMicroRate

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticLastPowerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def fixedCost (o : Optic Z β) (q : Plan β) (C K : ℝ) :=
  lastBill o.C (starter o C) (chargeD o q C K) (64*(1+K)*C)

theorem fixedCost_nn (o : Optic Z β) (q : Plan β) (C K : ℝ) :
    0 ≤ fixedCost o q C K :=
  lastBill_nn (starter_nn _ _) (chargeD_nn _ _ _ _) _ _

theorem last_power (o : Optic (Space Ω) β)
    (h : Channel a W₀ j (Real.exp t) M hG) (v : UnitTorusDomain) (b : Bare a z K)
    (hl : loss q (ticks a) ≤ 1/2) (hu : ‖v.val‖ ≤ C*Real.exp t^2)
    (hv : ‖(a.pre j).A z v‖ ≤ C) (hs : a.τ ≤ stage t i) (hs' : width t i^2 ≤ 64*a.τ)
    (hn : 1 ≤ (n:ℝ)) (hn' : 1/4^n ≤ a.τ) :
    Fourth.Cost (v:UV) (fixedCost o q C K * n^4 *
      (Real.exp t^4 + mass (reads hG v t i))) := by
  have hr := h.small.shrink (width_pos t i) (width_le t i)
  have hc := last_cost o h v hl hu hv hs
  have hd := lastD o h v b hl hu hv hs hs'
  have he : a.τ ≤ width t i ^ 2 := by rw [width_sq]; linarith only [hs,stage_pos t i]
  have h₁ : width t i ^ 2 * ‖(matrixHeat G hG).D v‖ ≤
      (64*(1+K)*C) * (Real.exp t)^2 := by
    rw [mul_assoc (64*_)]
    refine h.free_global b hs' v hu ?_
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)
  have h₂ : (Real.exp t^2)^4 ≤ Real.exp t^4 + mass (reads hG v t i) := by
    refine le_trans ?_ (le_add_of_nonneg_right (mass_nn _))
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_of_le_one (Real.exp_pos _).le (by linarith only [h.small.unit]) (by decide)) _
  have hx := add_nonneg (by positivity : 0 ≤ Real.exp t ^ 4) (mass_nn (reads hG v t i))
  exact (micro (hG:=hG) (o.smooth hr o.hi (le_max_right _ _)) hr o.hi.le n v).mono
    (last_rate hc hd (shrink (hn'.trans he) (norm_nonneg _) h₁ h₂) (starter_nn _ _) hx hn)

end Critical.Shield.Spatial.Quartic
