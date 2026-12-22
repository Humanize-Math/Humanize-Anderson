import Critical.OriginMatrixMeter

/-! Scale bookkeeping for the corrected plane wave. These estimates
hold simultaneously for all matrix directions and short frequencies. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originMatrixPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

theorem first_quotient (s : Gauge W φ m B A) (p : Fit N A θ) :
    Tangent.Radii.radius N A θ 0 ^ 2 / s.startTime ≤ startFactor B*root N^2 := by
  let i := (record s.pos 0).i
  let σ := Tangent.Radii.radius N A θ 0
  have he : σ ≤ i.ε * root N := by
    unfold i
    rw [record_scale]
    exact p.first.2
  have hs : σ^2 ≤ i.ε^2*root N^2 :=
    (pow_le_pow_left₀ (p.pos (Nat.zero_le _)).le he 2).trans_eq (mul_pow _ _ _)
  have hi := i.positive
  have hb := (s.start 0).hb
  have ht : 1/s.startTime ≤ startFactor B * (1/i.ε^2) :=
    (micro_compare (by norm_num : (0:ℝ) ≤ 2+1) hb i).trans_eq (mul_comm _ _)
  rw [← mul_one_div]
  exact (mul_le_mul hs ht (one_div_nonneg.mpr s.startTime_pos.le)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (by field_simp; ring)

theorem first_prefactor (s : Gauge W φ m B A) (p : Fit N A θ) :
    prefactor s (Tangent.Radii.radius N A θ 0 ^ 2) ≤ liftFactor q B * root N^2 := by
  have hx : 1 ≤ root N := Real.one_le_rpow p.positive.le (by norm_num)
  have hb := q.beta
  have hm := q.setup.bound
  let σ := Tangent.Radii.radius N A θ 0
  rw [prefactor,liftFactor,add_mul]
  refine add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx)) ?_
  have hd := mul_le_mul_of_nonneg_left (first_quotient s p)
    (by positivity : 0 ≤ 8000000*q.setup.potential)
  unfold startFactor at hd
  refine le_trans (le_of_eq ?_) (hd.trans_eq ?_) <;> ring

theorem field_product {t : ℝ} (ht : 0 < t)
    (hl : h.liftCost j R t ≤ 1) (hd : prefactor s t * h.liftCost j R t ≤ 1) :
    t*h.fieldCost j R t ≤ 5 := by
  have hp : 1 ≤ prefactor s t := le_trans (by norm_num) (prefactor_le s ht).1
  let Y := h.startCost + j*layerCharge s t R
  have hy : 0 ≤ Y := add_nonneg h.startCost_nn (mul_nonneg (Nat.cast_nonneg _)
    (by unfold layerCharge; positivity))
  have hs : t*Y ≤ h.liftCost j R t := by
    have hh := le_mul_of_one_le_left (mul_nonneg ht.le hy) (one_le_pow₀ (n := 9) hp)
    change _ ≤ 4*(400*prefactor s t^9*t*Y)
    have hh' := mul_nonneg ht.le hy
    linarith only [hh,hh']
  rw [fieldCost,mul_add,show t*(4*(prefactor s t/t*h.liftCost j R t)) =
      4*(prefactor s t*h.liftCost j R t) by field_simp]
  change t*Y+_ ≤ _
  linarith only [hs,hl,hd]

theorem matrix_small (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ → w.2.1.2.1^2*N ≤ 64 →
    ∀ j < s.grid.k, let σ := Tangent.Radii.radius N A θ 0
                    let L := h.liftCost j (Real.exp (-b*A)) (σ^2)
                    let D := h.fieldCost j (Real.exp (-b*A)) (σ^2)
                    s.grid.t j ≤ σ^2 → h.Activation j (Real.exp (-b*A)) →
                    4096*L+1600000*σ^2*D*L +
                      (∫ z, h.totalBill σ j z ∂ν₀) * (σ^2*s.reserve) ≤ 1/100 := by
  let C := 1600*liftFactor q B^9*(8*Real.sqrt (Outer.energyPrice φ)+128*|J|+1)
  let d := liftFactor q B
  let b₀ := 2*((q.setup.potential+1)*|startFactor B|)
  have hp' := q.setup.bound
  filter_upwards [layer_control (W := W) (φ := φ) q B hb,
    grows.eventually (eventually_ge_atTop (16:ℝ)),grows.eventually (eventually_ge_atTop (Real.exp 1)),
    grows.eventually (eventually_ge_atTop (2000000000*C)),
    grows.eventually (eventually_ge_atTop (d*C)),
    bill_weighted W φ m B hb (C := b₀) (by unfold b₀; positivity) 2] with N hN h₁ h₂ h₃ h₄ h₅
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
  have hl' : L ≤ 1/2000000000 := by
    apply le_of_mul_le_mul_right _ hx'
    linarith only [hc,h₃,mul_le_mul_of_nonneg_left (le_self_pow₀ hx (by decide : (10:ℕ) ≠ 0)) h₀]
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
  have hi := (mul_le_mul_of_nonneg_left hh (integral_nonneg (μ := ν₀)
    (h.totalBill_nn σ j))).trans (h₅ h p j hj hσ ha)
  linarith only [hi,hl',mul_le_mul_of_nonneg_right hy h₀]

end Room
end Gauge
end Critical.Shield.Method.Vary
