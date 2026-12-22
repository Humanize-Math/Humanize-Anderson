import Critical.TransitFineScale
import Critical.AnnulusBallKinetic
import Critical.AnnulusAdd
import Critical.TransitCloudRun

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFineAdvanceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot

namespace Slice

def multiplier (m : Method q.setup) (K : ℝ) :=
  16 + 2*q.setup.M*responseGain m*(1+Board.sensorCost q K)

theorem multiplier_min (m : Method q.setup) (K : ℝ) : 16 ≤ multiplier m K := by
  have hm := q.setup.nonneg
  have hr := responseGain_nonneg m
  have hs := Board.sensorCost_nn q K
  exact le_add_of_nonneg_right (by positivity)

end Slice

open Slice
namespace Room
variable (h : s.Room w) {i : ℕ} (z : ℕ → Ω) (v : Input)
    (V : ℕ → UnitTorusOperator)
local notation "t₀" => s.grid.t (j+1)
local notation "D₀" => multiplier m K
local notation "Q₀" => Board.sensorCost q K

theorem update_price (hj : j < s.grid.k) (hp : RateProbes s K) {U : ℝ}
    (hv : ∀ x, ‖h.vectorRate j z v (V i) x‖ ≤ U)
    (hd : t₀*‖V j - V i‖ ≤ U) (x : UnitTorus) :
    ‖h.vectorRate j z v (V j) x‖ ≤ (1+Q₀)*U := by
  have hh : h.vectorRate j z v (V j) x =
      h.vectorRate j z v (V i) x + h.vectorRate j z 0 (V j - V i) x := by
    refine funext fun a => ?_
    have he := h.slope_add hj z v (V i) (V j - V i)
      (testing (m.C*(⌊A⌋₊:ℝ)*Real.sqrt t₀) x) ((m.probes (Real.sqrt t₀)).p a x)
    rw [show V i + (V j - V i) = V j by abel] at he
    exact he
  rw [hh,add_mul,one_mul]
  refine (norm_add_le _ _).trans (add_le_add (hv x) ?_)
  refine (h.kinetic_sensor hj z (v:=0) (D:=V j - V i) hp ?_ le_rfl x).trans ?_
  · simp [Trajectory.Body.kinetic]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hd (Board.sensorCost_nn q K)

private theorem update_advance (hj : j+1 < s.grid.k) (hp : RateProbes s K)
    {U : ℝ} (hU : 0 ≤ U)
    (hv : ∀ x, ‖h.vectorRate j z v (V i) x‖ ≤ U)
    (hd : t₀*‖V j - V i‖ ≤ U)
    (hu : V (j+1) = V j + s.update j (h.maskRate j z v (V j))) :
    s.grid.t (j+1+1) * ‖V (j+1) - V i‖ ≤ D₀ * U := by
  have hm := q.setup.nonneg
  have hr := responseGain_nonneg m
  have hs := Board.sensorCost_nn q K
  have ht := s.grid.pos (j+1)
  have he := h.update_price z v V (Nat.lt_of_succ_lt hj) hp hv hd
  have hl : 0 ≤ (1+Q₀)*U := by positivity
  have hc := update_norm s j _ (mul_nonneg hr hl)
    (fun x => h.local_sensor z v (V j) hl x (fun y _ => he y))
  rw [hu,add_sub_right_comm]
  refine (mul_le_mul (Slice.growth s hj) ((norm_add_le _ _).trans
    (add_le_add le_rfl hc)) (norm_nonneg _) (by positivity)).trans ?_
  rw [priceAt,mul_add]
  have hw : 2*t₀*(q.setup.M/t₀*(responseGain m*((1+Q₀)*U))) =
      2*q.setup.M*responseGain m*(1+Q₀)*U := by field_simp; ring
  rw [hw,Slice.multiplier,add_mul 16]
  exact add_le_add (by linarith only [hd,hU]) le_rfl

theorem update_iterate (hi : i ≤ j) (hj : j < s.grid.k) (hp : RateProbes s K)
    {U : ℝ} (hU : 0 ≤ U)
    (hv : ∀ l ∈ Finset.Icc i j, ∀ x, ‖h.vectorRate l z v (V i) x‖ ≤ 16^(l-i)*U)
    (hu : h.Follows z v V i j) (x : UnitTorus) :
    ‖h.vectorRate j z v (V j) x‖ ≤ (1+Q₀)*(D₀^(j-i)*U) := by
  have hD : 0 ≤ D₀ := le_trans (by norm_num) (multiplier_min _ _)
  have he (l) (hl : l ∈ Finset.Icc i j) (y) :
      ‖h.vectorRate l z v (V i) y‖ ≤ D₀^(l-i)*U :=
    (hv l hl y).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (multiplier_min _ _) _) hU)
  refine h.update_price z v V hj hp (he j (Finset.mem_Icc.mpr ⟨hi,le_rfl⟩)) ?_ x
  suffices hh : ∀ l, i ≤ l → l ≤ j →
      s.grid.t (l+1)*‖V l - V i‖ ≤ D₀^(l-i)*U from hh j hi le_rfl
  intro l hl
  induction hl with
  | refl => intro; simpa using hU
  | @step l h₁ ih =>
    intro h₂
    have hl := Nat.le_of_succ_le h₂
    rw [Nat.succ_sub h₁,pow_succ',mul_assoc]
    exact h.update_advance z v V (h₂.trans_lt hj) hp (by positivity)
      (he l (Finset.mem_Icc.mpr ⟨h₁,hl⟩)) (ih hl) (hu l (Finset.mem_Ico.mpr ⟨h₁,h₂⟩))

end Room


end Gauge
end Critical.Shield.Method.Vary
