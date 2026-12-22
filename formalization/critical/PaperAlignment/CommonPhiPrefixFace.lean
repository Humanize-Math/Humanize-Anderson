import PaperAlignment.CommonPhiPrefixComparison
import PaperAlignment.CommonPhiMicroMesh

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPrefixFaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "f₀" => Mass.unitVector

def prefixCost (q : Plan β) (B : ℝ) :=
  let K := meshRatio B * q.setup.potential
  K^2/(10*q.setup.δ)+2*K

theorem prefix_bound {i : Cutoff} (hi : n ≤ i.length) {t : ℝ} (ht : 0 < t) (ht' : t ≤ i.ε^2)
    (hj : j ≤ a.grid.k) :
    t*‖h.phase j z‖ ≤ meshRatio B * q.setup.potential := by
  have he : t ≤ meshRatio B*a.startTime := by
    refine ht'.trans ?_
    have hh := mesh_start (a:=a) hi
    rw [a.grid.start] at hh
    exact hh
  have hp := a.startTime_pos
  refine (mul_le_mul he (h.allowed.phiBounded hₐ hj z) (norm_nonneg _) (ht.le.trans he)).trans_eq ?_
  rw [mul_assoc,mul_div_cancel₀ _ hp.ne']

theorem prefix_linear {i : Cutoff} (hi : n ≤ i.length) (hj : j ≤ a.grid.k) (u : a.grid.arc j)
    (ht' : time (-u.val) ≤ i.ε^2)
    {E : Set (ℕ → Ω)} (hE : MeasurableSet E)
    (he : ∀ y ∉ E, h.phase j (restore W y) = h.phase 0 (restore W y)) :
    let t := time (-u.val)
    |h.capValue hj u + t*h.barePrice 0| ≤
      t*(t/(δ₀)*h.bareSize 0) + prefixCost q B * (P₀).real E := by
  intro t
  let R := (h.faceValue hj u).resolved
  let V y := h.phase 0 (restore W y)
  have hr : Integrable R (P₀) := h.face_integrable hj u
  have hv : Integrable V (P₀) := h.bare_integrable (Nat.zero_le _)
  have ht := time_pos (-u.val)
  have hd : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  obtain ⟨hG,hs⟩ := h.allowed.phiSymbol hₐ j
  have hh (y : ℕ → Ω) : |driftRate t (R y) + readMode (h.phase j (restore W y))| ≤
      t/(δ₀) * ‖h.phase j (restore W y) f₀‖^2 :=
    drift_estimate (h.faceValue hj u) y hG hs
  rw [cap_drift_eq]
  refine prefix_average hr hv hE (h.bare_size_int (Nat.zero_le _)) ht hd ?_ ?_
  · intro y hy
    have hh' := hh y
    rw [he y hy] at hh'
    exact hh'
  · intro y
    exact prefix_error ht hd (h.prefix_bound (restore W y) hi ht ht' hj)
      (h.prefix_bound (restore W y) hi ht ht' (Nat.zero_le _)) (hh y)

end PhiPlane
end Critical.Shield.Prescribed
