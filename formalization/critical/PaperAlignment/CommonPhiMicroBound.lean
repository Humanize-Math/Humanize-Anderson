import PaperAlignment.CommonPhiMicroLayer

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMicroBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

open Gauge.Shot (channel)
variable {κ C η : ℝ}


open Micro
local notation "c₀" => cutoffGreenSymbol (a.grid.t (j+1)) 1

def microGrowth (q : Plan β) :=
  (1+4*q.setup.M/(10*q.setup.δ))*(1+q.setup.g) + (4+12*q.setup.M/(10*q.setup.δ))

theorem growth_one (q : Plan β) : 1 ≤ microGrowth q := by
  have hd := q.setup.pos
  have hM := q.setup.nonneg
  have hg := q.setup.ratio
  unfold microGrowth
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right hg.le) |>.trans (le_add_of_nonneg_right (by positivity))

def BothFaces (k : ℕ) (D : ℝ) :=
  ∀ i < k, ∀ hi : i < a.grid.k,
    |h.capValue hi.le (arcEnd a i)| ≤ D ∧
    |h.capValue hi (arcStart a (i+1))| ≤ D

private theorem next_price {d t t' X g : ℝ} (ht : 0 < t) (hu : 0 < t')
    (hh : t' ≤ (1+g)*t) (hx : 0 ≤ X) (hd : t*d ≤ X) : t'*d ≤ (1+g)*X := by
  by_cases hp : 0 ≤ d
  · refine (mul_le_mul_of_nonneg_right hh hp).trans ?_
    have hg : 0 ≤ 1+g := nonneg_of_mul_nonneg_left (hu.le.trans hh) ht
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hd hg
  exact (mul_nonpos_of_nonneg_of_nonpos hu.le (not_le.mp hp).le).trans
    (mul_nonneg (nonneg_of_mul_nonneg_left (hu.le.trans hh) ht) hx)

theorem bounded_price {k : ℕ} (hD : 0 ≤ D) (hK : k ≤ a.grid.k)
    (h₀ : a.grid.t 0*h.barePrice 0 ≤ D) (hh : h.BothFaces k D) :
    a.grid.t k*h.barePrice k ≤ microGrowth q ^ k * D := by
  have hd : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  have hm := q.setup.nonneg
  have hg := growth_one q
  induction k with
  | zero => simpa only [pow_zero,one_mul] using h₀
  | succ k ih =>
    have hi := ih (Nat.le_of_succ_le hK) (fun i h => hh i (Nat.lt_succ_of_lt h))
    have hu := one_le_pow₀ hg (n:=k)
    have hX : D ≤ microGrowth q ^ k * D := le_mul_of_one_le_left hD hu
    have hn := next_price (a.grid.pos k) (a.grid.pos (k+1)) (a.grid.step k hK).2
      (hD.trans hX) hi
    obtain ⟨hl,hr⟩ := hh k (Nat.lt_succ_self k) hK
    have hx := step_bound (a.grid.pos (k+1)) hd hm
      (cutoffGreenSymbol_pos (a.grid.pos (k+1)) zero_lt_one)
      (h.cap_free_bound (Nat.le_of_succ_le hK) (arcEnd a k) (end_time hK) hl)
      (h.cap_free_bound hK (arcStart a (k+1)) (end_time hK) hr) (h.price_jump hK) hn
    refine hx.trans ?_
    rw [pow_succ',mul_assoc (microGrowth q)]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hX
      (by positivity : 0 ≤ 4+12*q.setup.M/(δ₀)))).trans_eq ?_
    unfold microGrowth
    ring

theorem bounded_second (hD : 0 ≤ D)
    (h₀ : a.grid.t 0*h.barePrice 0 ≤ D) (hh : h.BothFaces (j+1) D) :
    (channel 0 0 (h.faceSecond hj)).re / (τ)^2 ≤
      1 + ((1+2*(δ₀))*D+(1+q.setup.g)*(microGrowth q ^ j * D))/(δ₀) := by
  have hd : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  have hg := q.setup.ratio
  have hp := zero_le_one.trans (growth_one q)
  have he := h.bounded_price hD hj.le h₀ (fun i hi => hh i (Nat.lt_succ_of_lt hi))
  have hs := next_price (a.grid.pos j) (a.grid.pos (j+1)) (a.grid.step j hj).2
    (show 0 ≤ microGrowth q ^ j * D by positivity) he
  exact second_bound (a.grid.pos (j+1)) hd (cutoffGreenSymbol_pos (a.grid.pos (j+1)) zero_lt_one)
    (cutoffGreenSymbol_le_time zero_lt_one) (by positivity) hD
    (h.cap_free_bound hj.le (arcEnd a j) (end_time hj) (hh j (Nat.lt_succ_self _) hj).1)
    (h.price_second hj) hs

end PhiPlane
end Critical.Shield.Prescribed
