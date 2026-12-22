import PaperAlignment.CommonPhiWalkIntegral
import PaperAlignment.CommonPhiWalkStep
import PaperAlignment.CommonPhiLowFace

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiWalkFaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def Tracking (δ t L X : ℝ) (P : ProbabilityMeasure Ω) (R : (ℕ → Ω) → UnitTorusOperator) :=
  (∫ z, costAt δ t (R z) ∂(Seed.product P : Measure (ℕ → Ω))) ≤ L^2*X ∧
  Integrable (fun z => costAt δ t (R z)) (Seed.product P : Measure (ℕ → Ω))

def atLeft (hj : j ≤ a.grid.k) (L X : ℝ) :=
  Tracking (δ₀) (a.grid.t j) L X P (h.faceValue hj (arcStart a j)).resolved

def atRight (hj : j < a.grid.k) (L X : ℝ) :=
  Tracking (δ₀) (τ) L X P (h.faceValue hj.le (arcEnd a j)).resolved

theorem walk_start_time (hj : j ≤ a.grid.k) : time (-(arcStart a j).val) = a.grid.t j := by
  change time (-a.grid.logPoint j) = _
  rw [a.grid.logPoint_time,min_eq_left hj]

theorem track_start (hX : D + a.grid.t 0*h.barePrice 0 ≤ X)
    (hu : |h.capValue (Nat.zero_le _) (arcStart a 0)| ≤ D) :
    h.atLeft (Nat.zero_le _) 1 X := by
  let Z := h.faceValue (Nat.zero_le _) (arcStart a 0)
  have he := walk_start_time (a:=a) (j:=0) (Nat.zero_le _)
  have hd : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  have hh (y : ℕ → Ω) : costAt (δ₀) (a.grid.t 0) (Z.resolved y) ≤
      a.grid.t 0*driftRate (a.grid.t 0) (Z.resolved y) +
      a.grid.t 0*readMode (h.phase 0 (restore W y)) := by
    obtain ⟨hG,hr⟩ := h.allowed.phiSymbol hₐ 0
    have hc := walk_begin Z y hG hr
    rw [he] at hc
    exact hc
  obtain ⟨hc,hi⟩ := walk_start (h.face_integrable (Nat.zero_le _) (arcStart a 0))
    (h.bare_integrable (j:=0) (Nat.zero_le _)) hd hh
  refine ⟨hc.trans ?_,hi⟩
  rw [one_pow,one_mul]
  exact (add_le_add (abs_le.mp (h.drift_cap (Nat.zero_le _) (arcStart a 0) he hu)).2
    le_rfl).trans hX

theorem track_arc (hf : j+1 < a.grid.k) (hL : 0 < L)
    (hu : |h.capValue hj.le (arcEnd a j)| ≤ D) (hv : |h.capValue hj.le (arcStart a j)| ≤ D)
    (hX : (2+q.setup.g)*D ≤ X) (h₀ : h.atLeft hj.le L X) : h.atRight hj (L+1) X := by
  let Y := h.faceValue hj.le (arcEnd a j)
  let Z := h.faceValue hj.le (arcStart a j)
  let g := q.setup.g
  have hs := walk_start_time (a:=a) (j:=j) hj.le
  have ht : time (-(arcEnd a j).val) = (τ) := end_time hj
  have hd : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  refine walk_step (a:=(τ)) (b:=(1+g)*(a.grid.t j)) (h.face_integrable hj.le (arcEnd a j))
    (h.face_integrable hj.le (arcStart a j)) hd hL h₀.2 h₀.1 ?_ ?_
  · intro y
    obtain ⟨hG,hh⟩ := h.allowed.phiSymbol hₐ j
    have hg : (1+q.setup.g)*time (-(arcStart a j).val) = time (-(arcEnd a j).val) := by
      rw [hs,ht,a.grid.full j hf]
    have hh' := walk_arc Y y hG hh Z rfl q.setup.ratio hg
    rw [ht,hs] at hh'
    exact hh'
  · have hh := (abs_le.mp (h.drift_cap hj.le (arcEnd a j) ht hu)).2
    have hg := q.setup.ratio
    have hh' := mul_le_mul_of_nonneg_left (abs_le.mp (h.drift_cap hj.le (arcStart a j) hs hv)).1
      (show 0 ≤ 1+q.setup.g by positivity)
    change (τ)*driftRate (τ) (h.faceMean hj.le (arcEnd a j)) -
      (1+g)*a.grid.t j*driftRate (a.grid.t j) (h.faceMean hj.le (arcStart a j)) ≤ _
    unfold g
    linarith only [hh,hh',hX]

end PhiPlane
end Critical.Shield.Prescribed
