import Critical.OriginMatrixReal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOriginDecayInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 450000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P
open Charge
variable {σ : ℝ}

private theorem layer_decay {L x C : ℝ} (h : 0 ≤ L) (hx : 1 ≤ x)
    (hc : L*x^10 ≤ C) (h₃ : 2000000000*C ≤ x) :
    L*x^4 ≤ 1/2000000000 ∧ L ≤ 1/2000000000 := by
  have ha : L*x^4 ≤ 1/2000000000 := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hx)
    linarith only [hc,h₃,mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx
      (by decide : 5 ≤ 10)) h]
  exact ⟨ha,(le_mul_of_one_le_right h (one_le_pow₀ hx)).trans ha⟩

theorem initial_decay (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ → w.2.1.2.1^2*N ≤ 64 →
    ∀ j < s.grid.k, let σ := Tangent.Radii.radius N A θ 0
                    let L := h.liftCost j (Real.exp (-b*A)) (σ^2)
                    let D := h.fieldCost j (Real.exp (-b*A)) (σ^2)
                    s.grid.t j ≤ σ^2 → h.Activation j (Real.exp (-b*A)) →
                    ((1/σ^2)*(4*σ^2*L*(2+L)) +
                      (∫ z, h.totalBill σ j z ∂ν₀))*root N^4 ≤ 1/50 ∧
                    (4096*L+1600000*σ^2*D*L +
                      (∫ z, h.totalBill σ j z ∂ν₀) * (σ^2*s.reserve))*root N^4 ≤ 1/100 := by
  let C := 1600*liftFactor q B^9*(8*Real.sqrt (Outer.energyPrice φ)+128*|J|+1)
  let d := liftFactor q B
  let b₀ := 2*((q.setup.potential+1)*|startFactor B|)
  have hp' := q.setup.bound
  filter_upwards [layer_control (W := W) (φ := φ) q B hb,
    grows.eventually (eventually_ge_atTop (16:ℝ)),grows.eventually (eventually_ge_atTop (Real.exp 1)),
    grows.eventually (eventually_ge_atTop (2000000000*C)),
    grows.eventually (eventually_ge_atTop (d*C)),
    bill_weighted W φ m B hb (C := b₀) (by unfold b₀; positivity) 6,
    bill_weighted W φ m B hb (C:=1) zero_le_one 4] with N hN h₁ h₂ h₃ h₄ h₅ h₆
  intro A θ s w h hp p hq j hj σ L D hσ ha
  have hn := zero_lt_one.trans p.positive
  obtain ⟨hl,hu⟩ := Plate.limits hp (hn.le.trans p.low)
  have hg : 0 < w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1 ▸ h.data.g_positive
  have ht : 0 < σ^2 := sq_pos_of_pos (p.pos (Nat.zero_le _))
  obtain ⟨h₀,hc⟩ := h.lift_rate hp p (small p hl hu h₁ h₂ hg hq) hq rfl
    (hN h p.low hl ht j hj.le)
  change 0 ≤ L at h₀
  change L*root N^10 ≤ C at hc
  have hx : 1 ≤ root N := by linarith only [h₁]
  have hx' := zero_lt_one.trans_le hx
  obtain ⟨hl₄,hl'⟩ := layer_decay h₀ hx hc h₃
  have hn₄ : 0 ≤ L*root N^4 := mul_nonneg h₀ (by positivity)
  constructor
  · have hh := h₆ h p j hj hσ ha
    rw [one_mul] at hh
    rw [show (1/σ^2)*(4*σ^2*L*(2+L)) = 4*L*(2+L) by field_simp; ring]
    linarith only [hh,hl₄,mul_le_mul_of_nonneg_right hl' hn₄]
  have hB := (s.start 0).hb
  have hβ := q.beta
  have hd : 0 ≤ d := by unfold d liftFactor; positivity
  have hf : prefactor s (σ^2)*L ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (first_prefactor s p) h₀).trans ?_
    apply le_of_mul_le_mul_right _ hx'
    have hh := (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hx (by decide : 3 ≤ 10)) h₀).trans hc
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hh hd).trans
      (h₄.trans_eq (one_mul _).symm))
  have hy : σ^2*D ≤ 5 := h.field_product ht (hl'.trans (by norm_num)) hf
  have hh : 2*(σ^2*s.reserve) ≤ b₀*root N^2 := by
    have hk := (first_quotient s p).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    unfold reserve b₀
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hk
      (by positivity : 0 ≤ 2*(q.setup.potential+1))).trans_eq ?_) <;> ring
  have hw : 2*(σ^2*s.reserve)*root N^4 ≤ b₀*root N^6 :=
    (mul_le_mul_of_nonneg_right hh (pow_nonneg hx'.le 4)).trans_eq (by ring)
  have hi := (mul_le_mul_of_nonneg_left hw (integral_nonneg (μ := ν₀)
    (h.totalBill_nn σ j))).trans (h₅ h p j hj hσ ha)
  linarith only [hi,hl₄,mul_le_mul_of_nonneg_right hy hn₄]

end Room
end Gauge
end Critical.Shield.Method.Vary
