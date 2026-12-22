import PaperAlignment.ReferencePower
import PaperAlignment.FiniteCapped
import Critical.Clock

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance finiteAnchorRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def gaugeRadius (N : ℝ) := (2/N)^4

theorem anchor_range (hn : 2 ≤ N) (hm : N ≤ M) :
    1/(⌊M⌋₊:ℝ)^4 ≤ gaugeRadius N := by
  have hh := Nat.lt_floor_add_one M
  have hp : (0:ℝ) < ⌊M⌋₊ := by linarith only [hn,hm,hh]
  rw [←one_pow 4,←div_pow,gaugeRadius]
  exact pow_le_pow_left₀ (by positivity) ((div_le_div_iff₀ hp (by linarith)).mpr
    (by linarith only [hn,hm,hh])) _

theorem anchor_cost (hβ : 0 < β) (C K D : ℝ) :
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ ∀ᶠ N in atTop,
      let a := 2/N
      let d := gaugeRadius N
      0 ≤ d ∧ d ≤ β/256 ∧ a^3 ≤ 1 ∧
      (d ^ (3/4:ℝ))^2 = (a^3)^2 ∧
      C*d + K*Real.sqrt d ≤ U/N^2 ∧ U/N^2 ≤ 1/64 ∧
      (1/8+2*D)*a^3 ≤ V/N^3 ∧ V/N^3 ≤ 1/(8*N) := by
  let U := (|C|+|K|)*4
  let V := (1/8+2*|D|)*8
  have hu : 0 ≤ U := by unfold U; positivity
  have hv : 0 ≤ V := by unfold V; positivity
  have ht : Tendsto (fun n : ℝ => gaugeRadius n) atTop (𝓝 0) := by
    simpa [gaugeRadius] using ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop
      (tendsto_id (α:=ℝ))).pow 4
  refine ⟨U,V,hu,hv,?_⟩
  filter_upwards [ht.eventually (ge_mem_nhds (by positivity : 0 < β/256)),
    eventually_ge_atTop (2:ℝ),eventually_ge_atTop (64*U),eventually_ge_atTop (8*V)]
    with N hd hn hU hV
  have hN : 0 < N := by linarith
  let a := 2/N
  have ha : 0 < a := by unfold a; positivity
  have hb : a ≤ 1 := (div_le_one hN).mpr hn
  have hc : N ≤ N^2 := by nlinarith only [hn]
  refine ⟨by unfold gaugeRadius; positivity,hd,pow_le_one₀ ha.le hb,?_,?_,?_,?_,?_⟩
  · have he : (a^4)^((3:ℝ)/4) = a^3 := by
      rw [←Real.rpow_natCast_mul ha.le,show (↑(4:ℕ):ℝ)*(3/4) = (↑(3:ℕ):ℝ) by norm_num,
        Real.rpow_natCast]
    exact congrArg (·^2) he
  · change C*a^4+K*Real.sqrt (a^4) ≤ _
    rw [show a^4=(a^2)^2 by ring,Real.sqrt_sq (sq_nonneg a)]
    have hsq : (a^2)^2 ≤ a^2 := by
      rw [sq (a^2)]
      exact mul_le_of_le_one_left (sq_nonneg a) (pow_le_one₀ ha.le hb)
    calc
      C*(a^2)^2+K*a^2 ≤ |C| *a^2+|K| *a^2 := add_le_add
        (mul_le_mul (le_abs_self _) hsq (by positivity) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg a))
      _ = U/N^2 := by unfold U a; ring
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hc,hU]
  · calc
      _ ≤ (1/8+2*|D|)*(2/N)^3 :=
        mul_le_mul_of_nonneg_right (by linarith only [le_abs_self D]) (by positivity)
      _ = V/N^3 := by unfold V; ring
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (hV.trans hc) hN.le]

end Gauge
end Critical.Shield.Method.Vary
