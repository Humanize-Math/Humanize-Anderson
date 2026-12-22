import PaperAlignment.EarlierPanelRow

/-! A missing middle link is already in the crude separation regime in earlier units. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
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
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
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


variable {K₂ Z y : ℝ} {hk : k < endIndex}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)


variable {d} {X : TangentV} {r κ : ℝ} {e : s.Shot y} {g : TrueRule q}
local notation "σ₀" => scaling w A (r₀) X



omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem earlier_panel_width {A Z : ℝ} (hA : 10 ≤ A) (hZ : 30 ≤ Z) :
    4*A^2 ≤ (⌊A⌋₊:ℝ)^Z := by
  let k := (⌊A⌋₊:ℝ)
  have he : A < k+1 := Nat.lt_floor_add_one _
  have hh : 4 ≤ k := by linarith only [hA,he]
  have hk : 1 ≤ k := by linarith only [hh]
  have h : 2*A ≤ k^2 := by nlinarith only [he,hh]
  refine le_trans (b:=k^4) ?_ ?_
  · exact le_trans (le_of_eq (by ring)) ((pow_le_pow_left₀ (by linarith only [hA]) h 2).trans_eq
      (by ring))
  simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hk
    (show (↑(4:ℕ):ℝ) ≤ Z by norm_num; linarith only [hZ])

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem earlier_panel_exponent {A γ c m₀ κ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hA : 1 ≤ A) (hm : 1 ≤ m₀) (h : c+1+κ/6 ≤ 2*γ*A) :
    c*A-γ*(m₀*(2*A^2)) ≤ -(κ/6*(m₀-1)) + -A := by
  have ha := zero_lt_one.trans_le hA
  have hm' := zero_lt_one.trans_le hm
  have he := mul_le_mul_of_nonneg_right h (show 0 ≤ m₀*A by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hm (show 0 ≤ (c+1)*A by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hA (show 0 ≤ κ/6*m₀ by positivity)
  linarith only [he,h₁,h₂,hκ]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem earlier_panel_gap {A Z m₀ b r : ℝ} (hA : 10 ≤ A) (hZ : 30 ≤ Z) (hm : 1 ≤ m₀)
    (hb : 0 ≤ b) (h : b ≤ r/(⌊A⌋₊:ℝ)^Z) :
    2*A^2 ≤ m₀*(2*A^2) ∧ m₀*(2*A^2)*b ≤ m₀*r/2 := by
  have hv := earlier_panel_width hA hZ
  have hp := lt_of_lt_of_le (show 0 < 4*A^2 by nlinarith only [hA]) hv
  have ht := (mul_le_mul_of_nonneg_left hv hb).trans ((le_div_iff₀ hp).mp h)
  refine ⟨le_mul_of_one_le_left (by positivity) hm,?_⟩
  linarith only [mul_le_mul_of_nonneg_left ht (zero_le_one.trans hm)]

end Board
end Gauge
end Critical.Shield.Method.Vary