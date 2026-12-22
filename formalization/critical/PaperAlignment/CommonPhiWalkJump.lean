import PaperAlignment.CommonPhiWalkFace

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiWalkJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {X L : ℝ}

theorem track_jump (hL : 0 < L)
    (hu : |h.capValue hj.le (arcEnd a j)| ≤ D) (hv : |h.capValue hj (arcStart a (j+1))| ≤ D)
    (hX : 2*D ≤ X) (h₀ : h.atRight hj L X) : h.atLeft hj (L+1) X := by
  let Y := h.faceValue hj.le (arcEnd a j)
  let Z := h.faceValue hj (arcStart a (j+1))
  let s := -a.grid.logPoint (j+1)
  let g := m.rawRule W a.grid (α₀) (⌊n⌋₊:ℝ)
  let hn := a.rolling_good.2.1.1
  let b := h.allowed.base
  have ht := end_time hj
  have hd : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  refine walk_step (a:=-(τ)) (b:=-(τ)) (h.face_integrable hj (arcStart a (j+1)))
    (h.face_integrable hj.le (arcEnd a j)) hd hL h₀.2 h₀.1 ?_ ?_
  · intro y
    let V := Phi.change g a.grid hₐ hn b (restore W y) j
    have hh : Added V.U (time s) V.M := by
      unfold s
      rw [ht]
      exact Micro.insertion V (a.grid.pos _) (Phi.correction_bound g a.grid hₐ hn b (restore W y) j)
    have he : Z.bare.V y = Y.bare.V y + V.U := rfl
    have hp : Z.bare.ref.D = Y.bare.ref.D := rfl
    have hx := walk_jump Y y Z hh he hp
    change δ₀*‖fluctuation (time s) (Z.resolved y)-fluctuation (time s) (Y.resolved y)‖^2 ≤
      time s*driftRate (time s) (Y.resolved y) - time s*driftRate (time s) (Z.resolved y) at hx
    unfold s at hx
    rw [ht] at hx
    rw [neg_mul,neg_mul,neg_sub_neg]
    exact hx
  · have hh := (abs_le.mp (h.drift_cap hj.le (arcEnd a j) ht hu)).2
    have hh' := (abs_le.mp (h.drift_cap hj (arcStart a (j+1)) ht hv)).1
    change -(τ)*driftRate (τ) (h.faceMean hj (arcStart a (j+1))) -
      -(τ)*driftRate (τ) (h.faceMean hj.le (arcEnd a j)) ≤ _
    linarith only [hh,hh',hX]

theorem track_left {k : ℕ} (hk : k ≤ a.grid.k)
    (hf : ∀ i < k, i+1 < a.grid.k)
    (hX : D + a.grid.t 0*h.barePrice 0 ≤ X) (hX' : (2+q.setup.g)*D ≤ X)
    (hD : 0 ≤ D)
    (hu : ∀ i < k, ∀ hi : i ≤ a.grid.k, |h.capValue hi (arcEnd a i)| ≤ D)
    (hv : ∀ i ≤ k, ∀ hi : i ≤ a.grid.k, |h.capValue hi (arcStart a i)| ≤ D) :
    h.atLeft hk (2*(k:ℝ)+1) X := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,mul_zero,zero_add]
    exact h.track_start hX (hv 0 le_rfl hk)
  | succ k ih =>
    have hh := ih (Nat.le_of_succ_le hk) (fun i hi => hf i (Nat.lt_succ_of_lt hi))
      (fun i hi => hu i (Nat.lt_succ_of_lt hi))
      (fun i hi => hv i (Nat.le_succ_of_le hi))
    have hj := hf k (Nat.lt_succ_self _)
    have ht := hu k (Nat.lt_succ_self k) (Nat.le_of_succ_le hk)
    have hr := h.track_arc (L:=2*(k:ℝ)+1) hk hj (by positivity) ht (hv k (Nat.le_succ k) (Nat.le_of_succ_le hk)) hX' hh
    have hX'' := (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right q.setup.ratio.le : 2 ≤ 2+q.setup.g) hD).trans hX'
    have hw := h.track_jump (L:=2*(k:ℝ)+1+1) hk (by positivity) ht (hv _ le_rfl hk) hX'' hr
    rw [Nat.cast_succ,show 2*((k:ℝ)+1)+1 = 2*k+1+1+1 by ring]
    exact hw

end PhiPlane
end Critical.Shield.Prescribed
