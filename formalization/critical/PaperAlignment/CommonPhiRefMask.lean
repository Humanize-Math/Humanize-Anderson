import PaperAlignment.CommonPhiHistory
import PaperAlignment.CommonPhiRefOperator

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiRefMaskFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
theorem ref_compare {η : ℝ} (hv : ‖((h.phiStrip hₐ).pre j).V z-((h.phiStrip h₂).pre j).V z‖ + 32*ε/τ ≤ η) :
    Above α₀ (((h.phiStrip hₐ).pre j).A z) α₂ (((h.phiStrip h₂).pre j).A z) τ (17*η*(τ/δ₀)) := by
  have ht := a.grid.pos (j+1)
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  have hη : 0 ≤ η := le_trans (by positivity) hv
  intro u
  let T := (((h.phiStrip hₐ).pre j).V z-((h.phiStrip h₂).pre j).V z) + (Screen.corr α₀ τ-Screen.corr α₂ τ)
  have hx : ‖T‖ ≤ η := (norm_add_le _ _).trans ((add_le_add le_rfl
    (Freeze.corr_sharp hₐ h₂ ht he hh)).trans hv)
  have hb : ((h.phiStrip hₐ).pre j).ref = ((h.phiStrip h₂).pre j).ref := (h.phi_formula hₐ z j).1.trans (h.phi_formula h₂ z j).1.symm
  have heq : Screen.level α₀ (Screen.form (((h.phiStrip hₐ).pre j).A z)) τ u =
      Screen.level α₂ (Screen.form (((h.phiStrip h₂).pre j).A z)) τ u + Local.quad T u := by
    rw [Screen.level,Screen.level,Screen.form,Screen.form,Sample.apply,Sample.apply,hb]
    simp only [T,Local.quad,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
      inner_sub_left,inner_add_left,Complex.sub_re,Complex.add_re]
    ring
  have hg := h.phiLower h₂ hj.le z (a.grid.step j hj).1 (a.grid.drift j hj).2 u
  have hm : ‖(u:UnitTorusL2)‖^2 ≤ τ/δ₀*Screen.level α₂ (Screen.form (((h.phiStrip h₂).pre j).A z)) τ u := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ τ/δ₀))
    rw [Screen.mass]
    exact le_of_eq (by field_simp; ring)
  rw [heq,add_mul,one_mul]
  refine add_le_add le_rfl (((le_abs_self _).trans (Local.quad_bound T _)).trans ?_)
  exact (mul_le_mul (hx.trans (by linarith only [hη] : η ≤ 17*η)) hm (sq_nonneg _)
    (by positivity)).trans_eq (by ring)

open private adjusted from PaperAlignment.CommonPrescribedMask
include hj he hh in
theorem ref_mask {η R : ℝ} (hl : 0 ≤ R) (hs : Switch R)
    (hv : ‖((h.phiStrip hₐ).pre j).V z-((h.phiStrip h₂).pre j).V z‖ + 32*ε/τ ≤ η) :
    ∀ x, |h.phiMask hₐ j z x - h.phiMask h₂ j z x| ≤ Gauge.gateRate m R*τ*η := by
  have ht := a.grid.pos (j+1)
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  have hη : 0 ≤ η := le_trans (by positivity) hv
  have h₁ := ref_compare hₐ h₂ h hj z he hh hv
  have h₂' := ref_compare h₂ hₐ h hj z he (fun i k => by rw [abs_sub_comm];exact hh i k)
    (η:=η) (by rwa [norm_sub_rev])
  have ht₁ : ∀ x, |(h.phiNode hₐ j).F z x - (h.phiNode h₂ j).F z x| ≤
      (R/m.H+R/δ₀)*((17*η*(τ/δ₀))*(2*m.H+1+6*δ₀)) := by
    exact VaryMatrix.decision_change (d := (h.phiStrip hₐ).pre j) (e := (h.phiStrip h₂).pre j)
      (z := z) ht hd (by positivity : 0 ≤ 17*η*(τ/δ₀))
      (h.phiLower hₐ hj.le z (a.grid.step j hj).1 (a.grid.drift j hj).2)
      (h.phiLower h₂ hj.le z (a.grid.step j hj).1 (a.grid.drift j hj).2)
      h₁ h₂' (m.probes _) m.pos hl hs (m.width.B*Real.sqrt τ) (m.C*(⌊n⌋₊:ℝ)*Real.sqrt τ)
  intro w
  exact (adjusted m (h.phiNode hₐ j) (h.phiNode h₂ j) z (m.input W a.grid ⌊n⌋₊ j)
    (Real.sqrt_pos.mpr ht) hl hs ht₁ w).trans_eq (by unfold Gauge.gateRate; ring)

end Allowed
end Critical.Shield.Prescribed
