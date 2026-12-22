import PaperAlignment.CommonPhiRay
import PaperAlignment.CommonPrescribedHistory

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiHistoryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

def phiInsert (a : Gauge W φ m B n) (hₐ : matrixCube Gₐ (1/8)) (j : ℕ) :=
  Gauge.insertCLM q.setup.M (a.grid.t (j+1))
    (Phi.operator hₐ (a.grid.pos (j+1)) a.rolling_good.2.1.1)

namespace Allowed
open Tangent VaryMatrix Method
open scoped ContinuousMap
open private adjusted from PaperAlignment.CommonPrescribedMask
open Gauge (amplification amplification_nonneg gateRate gateRate_nonneg historyExponent)
variable (hₐ : matrixCube Gₐ (1/8)) {L' : ℝ} {y : State}
  (h : Allowed a L x) (g : Allowed a L' y) {j : ℕ} (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

def phiNode (j : ℕ) := m.rawTest a.grid α₀ ⌊n⌋₊ j ((h.phiStrip hₐ).pre j)

def phiMask (j : ℕ) (z : Space Ω) :=
  (h.phiNode hₐ j).mask m.d (Real.sqrt_pos.mpr (a.grid.pos (j+1))) (m.input W a.grid ⌊n⌋₊ j) z

include hj in
theorem phiGateCompare {η : ℝ}
    (hk : ‖x.2.2-y.2.2‖*a.reserve ≤ η)
    (hv : ‖((h.phiStrip hₐ).pre j).V z - ((g.phiStrip hₐ).pre j).V z‖ ≤ η) :
    VaryMatrix.Above α₀ (((h.phiStrip hₐ).pre j).A z) α₀ (((g.phiStrip hₐ).pre j).A z)
      τ (17*η*(τ/δ₀)) := by
  have ht := a.grid.pos (j+1)
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  have he (i l) : |G x i l - G y i l| ≤ ‖x.2.2-y.2.2‖ := by
    rw [G,G,Matrix.of_apply,Matrix.of_apply,add_sub_add_left_eq_sub,← Real.norm_eq_abs]
    exact norm_le_pi_norm (x.2.2-y.2.2) (Trajectory.Body.index i l)
  obtain ⟨hG,hs⟩ := h.phiSymbol hₐ j
  obtain ⟨hH,hu⟩ := g.phiSymbol hₐ j
  refine Prescribed.compare_scaled ht hd hG hH hs hu
    (g.phiLower hₐ hj.le z (a.grid.step j hj).1 (a.grid.drift j hj).2)
    (norm_nonneg _) he hv (g.phiBounded hₐ hj.le z) ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) a.startTime_pos.le) (norm_nonneg _)).trans hk
  have hs : δ₀/τ ≤ a.reserve := by
    exact (div_le_div_of_nonneg_right
      (show δ₀ ≤ q.setup.potential+1 by linarith only [q.setup.small,q.setup.bound]) ht.le).trans
      (div_le_div_of_nonneg_left (add_nonneg q.setup.bound zero_le_one)
        a.startTime_pos (a.grid.first _ hj))
  have hh := (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans hk
  rw [← mul_div_assoc,div_le_iff₀ ht] at hh
  rwa [← mul_div_assoc,le_div_iff₀ hd]

include hj in
theorem phiMaskScaled {η R : ℝ} (hl : 0 ≤ R) (hs : Switch R)
    (hk : ‖x.2.2-y.2.2‖*a.reserve ≤ η)
    (hv : ‖((h.phiStrip hₐ).pre j).V z - ((g.phiStrip hₐ).pre j).V z‖ ≤ η) :
    ∀ x, |h.phiMask hₐ j z x - g.phiMask hₐ j z x| ≤ Gauge.gateRate m R*τ*η := by
  have ht := a.grid.pos (j+1)
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  have he := (norm_nonneg _).trans hv
  have h₁ := phiGateCompare hₐ h g hj z hk hv
  have h₂ := phiGateCompare hₐ g h hj z (show ‖y.2.2-x.2.2‖*a.reserve ≤ η by rwa [norm_sub_rev])
    (by rwa [norm_sub_rev])
  have ht₁ : ∀ x, |(h.phiNode hₐ j).F z x - (g.phiNode hₐ j).F z x| ≤
      (R/m.H+R/δ₀)*((17*η*(τ/δ₀))*(2*m.H+1+6*δ₀)) := by
    exact VaryMatrix.decision_change (d := (h.phiStrip hₐ).pre j) (e := (g.phiStrip hₐ).pre j)
      (z := z) ht hd (by positivity : 0 ≤ 17*η*(τ/δ₀))
      (h.phiLower hₐ hj.le z (a.grid.step j hj).1 (a.grid.drift j hj).2)
      (g.phiLower hₐ hj.le z (a.grid.step j hj).1 (a.grid.drift j hj).2)
      h₁ h₂ (m.probes _) m.pos hl hs (m.width.B*Real.sqrt τ) (m.C*(⌊n⌋₊:ℝ)*Real.sqrt τ)
  intro w
  exact (adjusted m (h.phiNode hₐ j) (g.phiNode hₐ j) z (m.input W a.grid ⌊n⌋₊ j)
    (Real.sqrt_pos.mpr ht) hl hs ht₁ w).trans_eq (by unfold Gauge.gateRate; ring)

#print axioms phiMaskScaled
theorem phiEvolve (k : ℕ) :
    ((h.phiStrip hₐ).pre (k+1)).V z = ((h.phiStrip hₐ).pre k).V z + phiInsert a hₐ k (h.phiMask hₐ k z) := rfl

include hj in
theorem phiUpdateScaled {η : ℝ} (hk : ‖x.2.2-y.2.2‖*a.reserve ≤ η)
    (hv : ‖((h.phiStrip hₐ).pre j).V z - ((g.phiStrip hₐ).pre j).V z‖ ≤ η) :
    ‖phiInsert a hₐ j (h.phiMask hₐ j z) - phiInsert a hₐ j (g.phiMask hₐ j z)‖ ≤ amplification m * η := by
  let L := switch_exists.choose
  have hh := switch_exists.choose_spec
  have hl : 0 ≤ L := hh.1.le
  let T := Phi.operator hₐ (a.grid.pos (j+1)) a.rolling_good.2.1.1
  have he := (norm_nonneg _).trans hv
  have ht := a.grid.pos (j+1)
  have hM := q.setup.nonneg
  have hf : ‖T‖ ≤ 1 := Phi.contract hₐ ht a.rolling_good.2.1.1
  have h₁ := multiplication_variation (h.phiMask hₐ j z) (g.phiMask hₐ j z)
    (mul_nonneg (mul_nonneg (gateRate_nonneg m hl) ht.le) he)
    (phiMaskScaled hₐ h g hj z hl hh.2 hk hv)
  refine (correction_variation q.setup.M τ T (Screen.multiplication (h.phiMask hₐ j z))
    (Screen.multiplication (g.phiMask hₐ j z))).trans
      ((mul_le_mul ?_ h₁ (norm_nonneg _) (by positivity : 0 ≤ q.setup.M/τ)).trans_eq ?_)
  · rw [ContinuousLinearMap.adjoint.norm_map,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hf).trans
      (mul_le_of_le_one_right (by positivity) hf)
  · change q.setup.M/τ * (gateRate m L*τ*η) = q.setup.M * gateRate m L * η
    field_simp
    ring

theorem phiHistoryScaled (hj : j ≤ a.grid.k) {η : ℝ} (hk : ‖x.2.2-y.2.2‖*a.reserve ≤ η)
    (hv : ‖h.base.V z - g.base.V z‖ ≤ η) :
    ‖((h.phiStrip hₐ).pre j).V z - ((g.phiStrip hₐ).pre j).V z‖ ≤ (1+amplification m)^j * η := by
  have hη := (norm_nonneg _).trans hv
  have hA := amplification_nonneg m
  induction j with
  | zero =>
    rw [pow_zero,one_mul]
    exact hv
  | succ k ih =>
    have hh := ih (Nat.le_of_succ_le hj)
    have h₁ : ‖x.2.2-y.2.2‖*a.reserve ≤ (1+amplification m)^k * η :=
      hk.trans (le_mul_of_one_le_left hη (one_le_pow₀ (le_add_of_nonneg_right hA)))
    have ht := phiUpdateScaled hₐ h g hj z h₁ hh
    rw [h.phiEvolve hₐ z,g.phiEvolve hₐ z,add_sub_add_comm,pow_succ',mul_assoc,add_mul (1:ℝ),one_mul]
    exact (norm_add_le _ _).trans (add_le_add hh ht)

theorem phiHistoryExp (hj : j ≤ a.grid.k) {η : ℝ} (hk : ‖x.2.2-y.2.2‖*a.reserve ≤ η)
    (hv : ‖h.base.V z - g.base.V z‖ ≤ η) :
    ‖((h.phiStrip hₐ).pre j).V z - ((g.phiStrip hₐ).pre j).V z‖ ≤
      Real.exp (historyExponent m*n) * η := by
  refine (phiHistoryScaled hₐ h g z hj hk hv).trans
    (mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans hv))
  have hA := amplification_nonneg m
  have he : 1+amplification m ≤ Real.exp (amplification m) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,historyExponent,mul_assoc,mul_comm (j:ℝ)]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hj).trans a.grid.count) hA

#print axioms phiHistoryExp
end Allowed
end Critical.Shield.Prescribed
