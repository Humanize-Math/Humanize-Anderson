import PaperAlignment.ReferencePower
import PaperAlignment.FiniteCapped
import Critical.Clock

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance finiteAnchorScalarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge
open TwoLoop.Physical TwoLoop.Return

variable {tail : TailRange}

open Reset LinearFlow LinearFlow.Meter Reset.Comparison


open TwoLoop.Return

theorem anchor_scalar {X Y : KineticMatrix} {a b U V : ℝ} (hn : 2 ≤ N)
    (hx : matrixCube X (1/128)) (ha : 1/(4*N) ≤ a) (ha' : a ≤ 1/8)
    (hu : U/N^2 ≤ 1/64) (hv : V/N^3 ≤ 1/(8*N))
    (hm : ∀ i j, |Y i j - X i j| ≤ U/N^2) (hb : |a-b| ≤ V/N^3) :
    1/(8*N) ≤ b ∧ matrixCube Y (1/32) ∧
    |couplingClock (Real.sqrt Y.det / (d₀*b)) - couplingClock (Real.sqrt X.det / (d₀*a))| ≤
      ((288*U + 128*V)/d₀)/N := by
  have hp : 0 < N := by linarith
  have hc : matrixCube Y (1/32) := by
    intro i j
    exact (abs_sub_le _ (X i j) _).trans ((add_le_add (hm i j) (hx i j)).trans
      (by linarith only [hu]))
  have ha₀ : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hh : 1/(4*N) = 2*(1/(8*N)) := by ring
  have hb₀ : 1/(8*N) ≤ b := by linarith only [hh,ha,abs_le.mp hb,hv]
  have hb₁ : 0 < b := lt_of_lt_of_le (by positivity) hb₀
  have hb₂ : b ≤ 1/4 := by linarith only [ha',hh,ha,abs_le.mp hb,hv]
  have hu₀ : matrixCube X (1/32) := fun i j => (hx i j).trans (by norm_num)
  have he {G : KineticMatrix} {x : ℝ} (hg : matrixCube G (1/32)) (hp : 0 < x)
      (hx : x ≤ 1/4) : 1 ≤ Real.sqrt G.det / (d₀*x) := by
    rw [le_div_iff₀ (mul_pos d₀_range.1 hp)]
    linarith only [abs_le.mp (det_control (by norm_num) le_rfl hg),
      mul_le_mul_of_nonneg_right d₀_range.2 hp.le,hx]
  refine ⟨hb₀,hc,(TwoLoop.clock_lipschitz (he hc hb₁ hb₂)
    (he hu₀ ha₀ (by linarith only [ha']))).trans ?_⟩
  rw [abs_sub_comm a b] at hb
  have hc' : 1/(8*N) ≤ a := by linarith only [hh,ha,ha₀]
  exact (TwoLoop.Physical.clock_lipschitz hu₀ hu hm (by positivity : 0 < 8*N)
    hb₀ hc' hb).trans_eq (by field_simp [hp.ne',d₀_range.1.ne']; ring)

end Gauge
end Critical.Shield.Method.Vary
