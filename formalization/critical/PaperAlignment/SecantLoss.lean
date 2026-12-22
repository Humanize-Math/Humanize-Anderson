import PaperAlignment.SecantPhysical
import PaperAlignment.SecantMassPrice

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantLossFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



theorem price_absorbed :
    ∀ᶠ N in atTop, ∀ h : ℝ, h ≤ Real.exp (N/500) →
      ((36*(8*N) + 2*(8*N)^2)/d₀ + N)*(Real.exp (-N/100)*(h+1)) ≤
        Real.exp (-(2*(1/400))*N) := by
  have hp := d₀_range.1
  let c := (416/d₀+1)
  have hc : 0 < c := by unfold c; positivity
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ)) (3/1000)
    (by norm_num)).const_mul (2*c)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),eventually_ge_atTop (1:ℝ)] with N he hn
  rw [Real.rpow_natCast] at he
  intro h hh
  have hN : 0 < N := zero_lt_one.trans_le hn
  have ha : ((36*(8*N)+2*(8*N)^2)/d₀+N) ≤ c*N^2 := by
    unfold c
    rw [add_mul,div_mul_eq_mul_div,one_mul]
    exact add_le_add (div_le_div_of_nonneg_right (by nlinarith only [hn]) hp.le)
      (by nlinarith only [hn])
  have hb : h+1 ≤ 2*Real.exp (N/500) := by
    rw [two_mul]
    exact add_le_add hh (Real.one_le_exp (by positivity))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (Real.exp_pos (-N/100)).le) (by positivity : 0 ≤ (36*(8*N)+2*(8*N)^2)/d₀+N)).trans ?_
  refine (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ Real.exp (-N/100) *
    (2 * Real.exp (N / 500)))).trans ?_
  have eq : Real.exp (-N/100)*Real.exp (N/500) =
      Real.exp (-(3/1000)*N)*Real.exp (-(2*(1/400))*N) := by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  calc
    _ = 2*c*N^2*(Real.exp (-N/100)*Real.exp (N/500)) := by ring
    _ = 2*c*(N^2*Real.exp (-(3/1000)*N))*Real.exp (-(2*(1/400))*N) := by rw [eq]; ring
    _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le he

theorem reading_bounds (hw : PowerWindow W φ m B J R N (ε/2))
    (hβ : β ≤ 1/100000000) (he : 0 < ε) (hn : 2 ≤ N) (hl : N ≤ L) (hu : L ≤ 2*N)
    (hx : x ∈ v.ReadingDomain N J R ε b) :
    ‖kinetic b‖ ≤ 1/16 ∧ (∀ i j, |G x i j-G b i j| ≤ β/1024) ∧
    matrixCube (v.frozenMatrix N (facePoint L x) b) (1/64) ∧
      1/(8*N) ≤ v.frozenVar N (facePoint L x) b := by
  have hs := chord_site hn hl hu (by linarith only [hβ]) hx.1 hx.2.1
  have hy : L ≤ -(facePoint L x).1 := by simp [facePoint]
  have hz : -(facePoint L x).1 < (⌊L⌋₊:ℝ)+1 := by simpa [facePoint] using Nat.lt_floor_add_one L
  exact hw v rfl hl hy hz hs b (chord_distance hn hl hu he hx.2.2)

end Gauge
end Critical.Shield.Method.Vary
