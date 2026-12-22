import PaperAlignment.EarlierPanelBill
import PaperAlignment.EarlierNearScale

/-! The observation volume cancels the scale denominator in the price for a missing middle link. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} {d : Board s w N θ M}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


variable {K₂ Z y : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)


variable {X : TangentV} {r κ : ℝ}
local notation "σ₀" => scaling w A (r₀) X




omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem earlier_panel_charged {n : ℕ} {a r φ κ B σ H : ℝ} (ha : 1 ≤ a)
    (hr : 0 < r) (hφ : 0 ≤ φ) (hκ : 0 ≤ κ) (hh : 0 ≤ H) (hσ : 0 < σ)
    (hB : φ*(2*a^25+5)^4 * (2*(a^2*(a^2*r)))^4 ≤ a^(n*2*5+127)) :
    ‖σ * φ‖ * (κ*r^4*(Real.exp B*(a^n*H/σ))) ≤
      κ*a^(n*2*5+127+n)*Real.exp B*H := by
  have ha' := zero_lt_one.trans_le ha
  have hw : r ≤ 2*(a^2*(a^2*r)) := by
    have hc := one_le_pow₀ (n:=2) ha
    have hl := le_mul_of_one_le_left hr.le hc
    exact hl.trans ((le_mul_of_one_le_left (mul_nonneg (sq_nonneg a) hr.le) hc).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num)))
  have hv : φ*r^4 ≤ a^(n*2*5+127) := by
    refine le_trans (le_trans ?_ hB) le_rfl
    exact mul_le_mul (le_mul_of_one_le_right hφ
      (one_le_pow₀ (by linarith only [show 0 ≤ a^25 by positivity])))
      (pow_le_pow_left₀ hr.le hw _) (by positivity) (by positivity)
  rw [Real.norm_of_nonneg (mul_nonneg hσ.le hφ),pow_add]
  exact le_trans (le_of_eq (by field_simp; ring)) ((mul_le_mul_of_nonneg_right hv
    (show 0 ≤ κ*a^n*Real.exp B*H by positivity)).trans_eq (by ring))

def earlierPanelPrice (g : TrueRule q) (A : ℝ) (n : ℕ) (u : ℝ) :=
  radialCost (half_pos g.hκ)*A^(n*2*5+127+n)*Real.exp (-(g.κ/6*(u-1)))

theorem earlier_panel_unit {hk : k < endIndex} {e : s.Shot y} {g : TrueRule q} {t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g K₂}
    (a : Fin (2*(2*n)+1)) (p : PT) {u H : ℝ} (hH : 0 ≤ H)
    (h : Bound ν₀ 128 ((t.panel a).paired p (Real.exp y) g.κ)
      (radialCost (half_pos g.hκ)*(Real.exp y)^4*
        (Real.exp (-(g.κ/6*(u-1)))*(A^((largePower θ (chosenPower Z) (2*n)))*d.paperMajor X H k/(scaling w A (r₀) X))))) :
    let i := candidate θ (chosenPower Z) k a
    let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
    let C₀ := pulsePrice (d.point e).S (d.site hi).S (g.L*A^2) A g.κ
    Bound ν₀ 128 (fun z => (scaling w A (r₀) X)*(C₀*(t.panel a).paired p (Real.exp y) g.κ z))
      (earlierPanelPrice g A (largePower θ (chosenPower Z) (2*n)) u*d.paperMajor X H k) := by
  intro i hi C₀
  have hc : 0 ≤ C₀ := by
    have := (d.point e).positive
    have hi' := (d.site hi).positive
    unfold C₀ pulsePrice
    positivity
  have hh := (d.charge_nn hk.le X).trans (d.charge_le_paperMajor hk.le X hH)
  simp_rw [←mul_assoc (scaling w A (r₀) X)]
  exact (h.scale ((scaling w A (r₀) X)*C₀)).mono (earlier_panel_charged (d.fit.positive.le.trans d.fit.low)
    (Real.exp_pos _) hc (radialCost_nn _) hh (Shot.factor_pos A (r₀) w.2.1.2.1 X) (t.volume a))

#print axioms earlier_panel_unit
end Board
end Gauge
end Critical.Shield.Method.Vary