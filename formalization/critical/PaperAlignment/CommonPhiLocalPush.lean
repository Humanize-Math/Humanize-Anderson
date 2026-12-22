import PaperAlignment.CommonPhiLocalMask

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLocalPushFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def bareMean (j : ℕ) := ∫ y, h.phase j (restore W y) ∂(P₀)

theorem mean_insert (hj : j < a.grid.k) :
    h.bareMean (j+1) = h.bareMean j +
      phiInsert a hₐ j (∫ y, h.mask j (restore W y) ∂(P₀)) := by
  let T := phiInsert a hₐ j
  have hi := h.mask_integrable j
  have ht := T.integrable_comp hi
  unfold bareMean
  simp_rw [h.evolve]
  rw [integral_add (h.bare_integrable hj.le) ht,T.integral_comp_comm hi]

theorem mean_fee {D : ℝ} (hd : 0 ≤ D) (hj : j ≤ a.grid.k)
    (hf : ∀ l < j, ∀ x, (P₀).real (h.fires l x) ≤ D) :
    ‖h.bareMean j - h.bareMean 0‖ ≤ (j:ℝ)*(q.setup.M/a.startTime*D) := by
  induction j with
  | zero => simp
  | succ l ih =>
    have hh := ih (Nat.le_of_succ_le hj) (fun k hk => hf k (Nat.lt_succ_of_lt hk))
    have ht : a.startTime ≤ a.grid.t (l+1) :=
      a.grid.start.symm.trans_le (a.grid.increasing (Nat.zero_le _) hj)
    have hc := insert_norm hₐ a l _ hd (fun x =>
      (h.mask_mean l x).trans (hf l (Nat.lt_succ_self _) x))
    have he := hc.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left q.setup.nonneg a.startTime_pos ht) hd)
    rw [h.mean_insert hj,add_sub_right_comm,Nat.cast_succ,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add hh he)

end PhiPlane
end Critical.Shield.Prescribed
