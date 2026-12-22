import Critical.TransitCloudScaled
import Critical.TransitCloudSensor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudOneInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def actionPrice (q : Plan β) (A : ℝ) (d : ℕ) :=
  q.setup.M*q.setup.loss.K*A^(d+1)

def rowGain (m : Method q.setup) (A : ℝ) (d : ℕ) (C ε : ℝ) :=
  (C/β)*(C/β+Real.sqrt (ε/(10*q.setup.δ))) * actionPrice q A d * responseGain m

def basicCost (q : Plan β) (A : ℝ) (d : ℕ) (C ε H T Z : ℝ) :=
  let L := regularSize q A d C
  let E := regularError q A d C ε
  H*L^2 + T*(E*(2*L+E)) + C/β*(Z*Real.sqrt (ε/(10*q.setup.δ)))

theorem rowGain_nonneg (m : Method q.setup) (d : ℕ) {C ε : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) :
    0 ≤ rowGain m A d C ε := by
  have ha := q.setup.nonneg
  have hb := q.beta
  have hc := q.setup.loss.pos
  have hd := responseGain_nonneg m
  unfold rowGain actionPrice
  positivity

theorem basicCost_nonneg (q : Plan β) (d : ℕ) {C ε H T Z : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hh : 0 ≤ H) (ht : 0 ≤ T) (hz : 0 ≤ Z) :
    0 ≤ basicCost q A d C ε H T Z := by
  have ha := q.setup.nonneg
  have hb := q.beta
  have hc := q.setup.loss.pos
  unfold basicCost regularSize regularError regularPrice leak
  positivity

private theorem scale_single {t p F Z Z' R G H M U : ℝ}
    (ht : 0 ≤ t) (hf : 0 ≤ F) (hr : 0 ≤ R) (hg : 0 ≤ G) (hu : 0 ≤ U)
    (hz : Z ≤ Z') (hp : t*p ≤ H) :
    t*(M+F*(Z*R+p*(G*U)*(F+R))) ≤ t*(M+F*(Z'*R)) + F*(F+R)*H*G*U := by
  have h₁ := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ F*(F+R)*G*U)
  have h₂ := mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ t*F*R)
  linarith only [h₁,h₂]

private theorem raw_price {i d : ℕ} (hj : j < s.grid.k)
    (ht : s.grid.t (j+1) ≤ A^d*s.grid.t (i+1)) :
    s.grid.t (j+1)*Shot.price s i j ≤ actionPrice q A d := by
  have hA := s.pos
  have hM := q.setup.nonneg
  unfold Shot.price
  rw [Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ (q.setup.M*A^d) ?_).trans ?_
  · intro l hl
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hl
    have hg := ht.trans (mul_le_mul_of_nonneg_left
      (s.grid.increasing (Nat.succ_le_succ hl) (hu.trans hj)) (pow_nonneg hA.le _))
    rw [priceAt,← mul_div_assoc,div_le_iff₀ (s.grid.pos _)]
    exact (mul_le_mul_of_nonneg_right hg hM).trans_eq (by ring)
  · rw [nsmul_eq_mul,Nat.card_Ico]
    have hn : (↑(j-i):ℝ) ≤ q.setup.loss.K*A :=
      (Nat.cast_le.mpr ((Nat.sub_le _ _).trans hj.le)).trans s.grid.count
    exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by unfold actionPrice; ring)

namespace Room
variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < j)
    (z : ℕ → Ω) (v : Input) (V : ℕ → UnitTorusOperator)
local notation "d₀" => h.faceContact (hi.trans hj)
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)

theorem one_budget {d : ℕ} {C ε Z U : ℝ} (hC : 0 ≤ C) (hU : 0 ≤ U)
    (ht : t₀ ≤ A^d*t₁) (hZ : ‖V j-V i‖ ≤ Z) :
    let T := sandwich (d₀) z v.2.1 (V i)
    let H := Real.sqrt (Shot.energy (div_pos (s.grid.pos (i+1))
      (by norm_num : (0:ℝ) < 16)) T)
    h.pairedBudget hj (hi.trans hj) z v V C ε (payment s i j (fun _ => responseGain m*U)) ≤
      t₀*basicCost q A d C ε H ‖T‖ Z + rowGain m A d C ε * U := by
  intro T H
  have hh : payment s i j (fun _ => responseGain m*U) =
      Shot.price s i j * (responseGain m*U) := by
    rw [payment,Shot.price,Finset.sum_mul]
  rw [hh]
  refine (h.paired_price hj (hi.trans hj) z v V hC ε _ hi.le ht).trans ?_
  exact scale_single (s.grid.pos _).le (div_nonneg hC q.beta.le)
    (Real.sqrt_nonneg _) (responseGain_nonneg m) hU hZ (raw_price hj ht)

end Room

end Gauge
end Critical.Shield.Method.Vary
