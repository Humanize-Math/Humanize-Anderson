import PaperAlignment.CommonPrescribedStrip
import PaperAlignment.CommonPrescribedRelative

/-! Scale-sensitive deterministic control of the actual decision function.
Only the prescribed screening symbol is fixed. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedMaskFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P
local notation "Q₀" => normalProduct (Seed.product P)

namespace Allowed
open Tangent VaryMatrix
open scoped ContinuousMap

private def two_tests (a b : Choice (Space Ω)) (z : Space Ω) : Choice Bool where
  F i y := if i = true then a.F z y else b.F z y
  measurable := Measurable.ite (measurable_fst (measurableSet_singleton true))
    ((a.measurable.comp measurable_prodMk_left).comp measurable_snd)
    ((b.measurable.comp measurable_prodMk_left).comp measurable_snd)
  range i y := by
    split
    · exact a.range _ _
    · exact b.range _ _

private theorem adjusted (m : Method q.setup) {t E L : ℝ} (a b : Choice (Space Ω)) (z : Space Ω)
    (η : Space Ω → C(UnitTorus,ℝ)) (ht : 0 < t) (hl : 0 ≤ L) (hs : Switch L)
    (he : ∀ y, |a.F z y - b.F z y| ≤ E) (x : UnitTorus) :
    |a.mask m.d ht η z x - b.mask m.d ht η z x| ≤ 2*L*E := by
  let c := two_tests a b z
  let ξ : Bool → C(UnitTorus,ℝ) := fun _ => η z
  have hh := c.mask_diff m.d ht ξ (u := true) (v := false)
    (x := x) (E := E) hs hl rfl (fun y _ => he y)
  exact hh

variable (hₐ : matrixCube Gₐ (1/8)) {L' : ℝ} {y : State}
  (h : Allowed a L x) (g : Allowed a L' y) {j : ℕ} (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

def node (j : ℕ) := m.rawTest a.grid α₀ ⌊n⌋₊ j ((h.strip hₐ).pre j)

def mask (j : ℕ) (z : Space Ω) :=
  (h.node hₐ j).mask m.d (Real.sqrt_pos.mpr (a.grid.pos (j+1))) (m.input W a.grid ⌊n⌋₊ j) z

include hj in
theorem gate_compare {η : ℝ}
    (hk : ‖x.2.2-y.2.2‖*a.reserve ≤ η)
    (hv : ‖((h.strip hₐ).pre j).V z - ((g.strip hₐ).pre j).V z‖ ≤ η) :
    VaryMatrix.Above α₀ (((h.strip hₐ).pre j).A z) α₀ (((g.strip hₐ).pre j).A z)
      τ (17*η*(τ/δ₀)) := by
  have ht := a.grid.pos (j+1)
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  have he (i l) : |G x i l - G y i l| ≤ ‖x.2.2-y.2.2‖ := by
    rw [G,G,Matrix.of_apply,Matrix.of_apply,add_sub_add_left_eq_sub,← Real.norm_eq_abs]
    exact norm_le_pi_norm (x.2.2-y.2.2) (Trajectory.Body.index i l)
  obtain ⟨hG,hs⟩ := h.symbol hₐ j
  obtain ⟨hH,hu⟩ := g.symbol hₐ j
  refine Prescribed.compare_scaled ht hd hG hH hs hu
    (g.lower hₐ hj.le z (a.grid.step j hj).1 (a.grid.drift j hj).2)
    (norm_nonneg _) he hv (g.bounded hₐ hj.le z) ?_ ?_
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
theorem mask_scaled {η R : ℝ} (hl : 0 ≤ R) (hs : Switch R)
    (hk : ‖x.2.2-y.2.2‖*a.reserve ≤ η)
    (hv : ‖((h.strip hₐ).pre j).V z - ((g.strip hₐ).pre j).V z‖ ≤ η) :
    ∀ x, |h.mask hₐ j z x - g.mask hₐ j z x| ≤ Gauge.gateRate m R*τ*η := by
  have ht := a.grid.pos (j+1)
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  have he := (norm_nonneg _).trans hv
  have h₁ := gate_compare hₐ h g hj z hk hv
  have h₂ := gate_compare hₐ g h hj z (show ‖y.2.2-x.2.2‖*a.reserve ≤ η by rwa [norm_sub_rev])
    (by rwa [norm_sub_rev])
  have ht₁ : ∀ x, |(h.node hₐ j).F z x - (g.node hₐ j).F z x| ≤
      (R/m.H+R/δ₀)*((17*η*(τ/δ₀))*(2*m.H+1+6*δ₀)) := by
    exact VaryMatrix.decision_change (d := (h.strip hₐ).pre j) (e := (g.strip hₐ).pre j)
      (z := z) ht hd (by positivity : 0 ≤ 17*η*(τ/δ₀))
      (h.lower hₐ hj.le z (a.grid.step j hj).1 (a.grid.drift j hj).2)
      (g.lower hₐ hj.le z (a.grid.step j hj).1 (a.grid.drift j hj).2)
      h₁ h₂ (m.probes _) m.pos hl hs (m.width.B*Real.sqrt τ) (m.C*(⌊n⌋₊:ℝ)*Real.sqrt τ)
  intro w
  exact (adjusted m (h.node hₐ j) (g.node hₐ j) z (m.input W a.grid ⌊n⌋₊ j)
    (Real.sqrt_pos.mpr ht) hl hs ht₁ w).trans_eq (by unfold Gauge.gateRate; ring)

#print axioms mask_scaled
end Allowed
end Critical.Shield.Prescribed
