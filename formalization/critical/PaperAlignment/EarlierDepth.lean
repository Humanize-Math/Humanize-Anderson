import Critical.SpatialRestartWide

/-! A is the physical logarithmic length in the Lean model. P is
the freely chosen separation exponent A from T:earlier. -/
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

def chosenPower (P : ℝ) : ℕ := max 32 ⌈P⌉₊
def pairStep (θ : ℝ) := pdepth θ 2 + 1
def lagRange (θ : ℝ) (p n : ℕ) := pdepth θ p + 1 + 2*n*pairStep θ
def historyDepth (θ : ℝ) (p n : ℕ) := 4*(lagRange θ p n+1)+1
def largePower (θ : ℝ) (p n : ℕ) := 2*historyDepth θ p n + p + 1

theorem large_exponent (P θ : ℝ) (n : ℕ) :
    P < (largePower θ (chosenPower P) n:ℝ) := by
  refine (Nat.le_ceil P).trans_lt (Nat.cast_lt.mpr ?_)
  unfold largePower chosenPower
  omega

theorem scale_floor (hA : 10 ≤ A) : 1 < (⌊A⌋₊:ℝ) ∧ A ≤ (⌊A⌋₊:ℝ)^2 := by
  have ht := Nat.lt_floor_add_one A
  have hl : 3 ≤ (⌊A⌋₊:ℝ) := by linarith
  exact ⟨by linarith, by nlinarith⟩

theorem wide_ratio (h : Fit N A θ) (g : Regime C N θ)
    (hA : 10 ≤ A) (hj : j ≤ endIndex) (hi : i ≤ j) (hl : j ≤ i+lagRange θ p n+1) :
    rad j ≤ (⌊A⌋₊:ℝ)^(largePower θ p n)*rad i := by
  have ha := h.positive.le.trans h.low
  have hd := scale_floor hA
  have he := h.site_ratio g hi hj
  have hh : A^(4*(j-i)) ≤ ((⌊A⌋₊:ℝ)^(largePower θ p n))^2 := by
    refine (pow_le_pow_left₀ (by linarith : 0 ≤ A) hd.2 _).trans ?_
    rw [←pow_mul,←pow_mul]
    apply pow_le_pow_right₀ hd.1.le
    unfold largePower historyDepth
    omega
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (h.pos (hi.trans hj)).le)
  rw [mul_pow]
  exact he.trans (mul_le_mul_of_nonneg_right hh (sq_nonneg _))

theorem enough_lag (h : Fit N A θ) (g : Regime C N θ)
    (hA : 10 ≤ A) (hk : k < endIndex)
    (hs : (⌊A⌋₊:ℝ)^(largePower θ p n+2)*r₀ ≤ R) (hu : R ≤ rad (k+1)) :
    lagRange θ p n ≤ k := by
  by_contra! hfail
  have hn := (scale_floor hA).1
  have he := wide_ratio (p := p) (n := n) h g hA hk (Nat.zero_le _) (by omega)
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hn (by omega))
    (h.pos (Nat.zero_le _)))) (hs.trans (hu.trans he))

theorem far_ratio (h : Fit N A θ) (hN : 2 ≤ N)
    (hj : j ≤ endIndex) (hi : i+(pdepth θ p+1) ≤ j) :
    A^p*rad i < rad j := by
  by_contra! hh
  have := span_depth h hN hj (by omega : i ≤ j) hh
  omega

end Board
end Gauge
end Critical.Shield.Method.Vary