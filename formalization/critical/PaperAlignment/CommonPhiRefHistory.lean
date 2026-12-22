import PaperAlignment.CommonPhiRefMask

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiRefHistoryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Allowed
open Tangent VaryMatrix
open scoped ContinuousMap
open Gauge (amplification amplification_nonneg gateRate gateRate_nonneg historyExponent)
variable {G₂ : KineticMatrix} (hₐ : matrixCube Gₐ (1/8)) (h₂ : matrixCube G₂ (1/8))
  (h : Allowed a L x) {j : ℕ} (hj : j < a.grid.k) (z : Space Ω)
  {ε : ℝ} (he : 0 ≤ ε) (hh : ∀ i k, |Gₐ i k-G₂ i k| ≤ ε)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ
local notation "α₂" => matrixHeat G₂ h₂

include hj he hh in
theorem ref_mask_update {η : ℝ} (hv :
    ‖((h.phiStrip hₐ).pre j).V z-((h.phiStrip h₂).pre j).V z‖ + 32*ε/τ ≤ η) :
    ‖phiInsert a hₐ j (h.phiMask hₐ j z) - phiInsert a hₐ j (h.phiMask h₂ j z)‖ ≤
      amplification m * η := by
  let L := switch_exists.choose
  have hb := switch_exists.choose_spec
  have hl : 0 ≤ L := hb.1.le
  let T := Phi.operator hₐ (a.grid.pos (j+1)) a.rolling_good.2.1.1
  have he' := he
  have ht := a.grid.pos (j+1)
  have he : 0 ≤ η := le_trans (by positivity) hv
  have hM := q.setup.nonneg
  have hf : ‖T‖ ≤ 1 := Phi.contract hₐ ht a.rolling_good.2.1.1
  have h₁ := multiplication_variation (h.phiMask hₐ j z) (h.phiMask h₂ j z)
    (mul_nonneg (mul_nonneg (gateRate_nonneg m hl) ht.le) he)
    (ref_mask hₐ h₂ h hj z he' hh hl hb.2 hv)
  refine (correction_variation q.setup.M τ T (Screen.multiplication (h.phiMask hₐ j z))
    (Screen.multiplication (h.phiMask h₂ j z))).trans
      ((mul_le_mul ?_ h₁ (norm_nonneg _) (by positivity : 0 ≤ q.setup.M/τ)).trans_eq ?_)
  · rw [ContinuousLinearMap.adjoint.norm_map,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hf).trans
      (mul_le_of_le_one_right (by positivity) hf)
  · change q.setup.M/τ * (gateRate m L*τ*η) = q.setup.M * gateRate m L * η
    field_simp
    ring

def refFee (a : Gauge W φ m B n) (j : ℕ) :=
  |q.setup.M/a.grid.t (j+1)| * (2*Phi.densityRate (a.grid.t (j+1)/(⌊n⌋₊:ℝ)^2))

include he hh in
theorem ref_insert_update :
    ‖phiInsert a hₐ j (h.phiMask h₂ j z) - phiInsert a h₂ j (h.phiMask h₂ j z)‖ ≤
      refFee a j * ε := by
  let f := m.rawRule W a.grid (matrixHeat G₂ h₂) (⌊n⌋₊:ℝ)
  have ht := a.grid.pos (j+1)
  have hn := a.rolling_good.2.1.1
  have hm := (Screen.multiplication_mask _ (f.range j ((h.phiStrip h₂).pre j) z)).norm_le
  refine (Phi.correction_ref (Phi.contract hₐ ht hn) (Phi.contract h₂ ht hn)
    hm q.setup.M τ).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Phi.operator_ref hₐ h₂ ht hn he hh) (by norm_num : (0:ℝ) ≤ 2))
    (abs_nonneg _)).trans_eq (by unfold refFee; ring)

def dependence (a : Gauge W φ m B n) : ℕ → ℝ
  | 0 => 0
  | i+1 => dependence a i + amplification m * (dependence a i + 32/a.grid.t (i+1)) + refFee a i

include he hh in
theorem ref_history (hj : j ≤ a.grid.k) :
    ‖((h.phiStrip hₐ).pre j).V z-((h.phiStrip h₂).pre j).V z‖ ≤ dependence a j*ε := by
  induction j with
  | zero =>
    change ‖h.base.V z-h.base.V z‖ ≤ _
    rw [sub_self,norm_zero,dependence,zero_mul]
  | succ k ih =>
    have hv := ih (Nat.le_of_succ_le hj)
    have h₁ := ref_mask_update hₐ h₂ h hj z he hh (add_le_add hv (le_refl (32*ε/a.grid.t (k+1))))
    have h₂' := ref_insert_update hₐ h₂ h (j:=k) z he hh
    rw [h.phiEvolve hₐ z,h.phiEvolve h₂ z,add_sub_add_comm,dependence]
    refine (norm_add_le _ _).trans ((add_le_add hv
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂'))).trans_eq ?_)
    ring

end Allowed
end Critical.Shield.Prescribed
