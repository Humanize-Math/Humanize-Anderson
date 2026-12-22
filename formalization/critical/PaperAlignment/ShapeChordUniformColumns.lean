import PaperAlignment.ShapeChordUniformLayer

/-! Initial mass estimates uniform over a closed segment of profiles. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance chordUniformColumnsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {t : ℝ}

theorem segment_lift_small (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (q : Plan β) (B J : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {u : Icc (0:ℝ) 1} {A θ : ℝ} {m : Method q.setup} {s : Gauge W (segment φ ψ u.val u.property) m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ → w.2.1.2.1^2*N ≤ 64 →
    ∀ j ≤ s.grid.k, let t := Tangent.Radii.radius N A θ 0 ^ 2
                    let L := h.liftCost j (Real.exp (-b*A)) t
                    (1/t)*(4*t*L*(2+L)) ≤ 1/100 := by
  let ρ := segment φ ψ 0 ⟨le_rfl,zero_le_one⟩
  let C := 1600*liftFactor q B^9*(8*Real.sqrt (Outer.energyPrice ρ)+128*|J|+1)
  filter_upwards [all_layer_control (W := W) q B hb,
    grows.eventually (eventually_ge_atTop (16:ℝ)),grows.eventually (eventually_ge_atTop (Real.exp 1)),
    grows.eventually (eventually_ge_atTop (2000*C))] with N hN h₁ h₂ h₃
  intro u A θ m s w h hp p hq j hj t L
  have hn := zero_lt_one.trans p.positive
  obtain ⟨hl,hu⟩ := Plate.limits hp (hn.le.trans p.low)
  have hg : 0 < w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1 ▸ h.data.g_positive
  have ht : 0 < t := sq_pos_of_pos (p.pos (Nat.zero_le _))
  obtain ⟨h₀,hc⟩ := h.lift_rate hp p (small p hl hu h₁ h₂ hg hq) hq rfl
    (hN h p.low hl ht j hj)
  change 0 ≤ L at h₀
  change L*root N^10 ≤ C at hc
  have hx : 1 ≤ root N := by linarith only [h₁]
  have hl' : L ≤ 1/2000 := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hx)
    linarith only [hc,h₃,mul_le_mul_of_nonneg_left (le_self_pow₀ hx (by decide : (10:ℕ) ≠ 0)) h₀]
  rw [show (1/t)*(4*t*L*(2+L)) = 4*L*(2+L) by field_simp; ring]
  nlinarith only [h₀,hl',mul_le_mul_of_nonneg_left hl' h₀]


theorem segment_noise_small (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {u : Icc (0:ℝ) 1} {A θ : ℝ} {s : Gauge W (segment φ ψ u.val u.property) m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ → w.2.1.2.1^2*N ≤ 64 →
    ∀ j < s.grid.k, let σ := Tangent.Radii.radius N A θ 0
                    let L := h.liftCost j (Real.exp (-b*A)) (σ^2)
                    s.grid.t j ≤ σ^2 → h.Activation j (Real.exp (-b*A)) →
                    ((16*σ^2*(B/h.data.i.ε^2)*L^2+8*σ^2*h.startCost*L) +
                      (∫ z, h.totalBill σ j z ∂ν₀) * (σ^2*(B/h.data.i.ε^2)))*
                      root N^50 ≤ 1/50 := by
  let ρ := segment φ ψ 0 ⟨le_rfl,zero_le_one⟩
  let C := 8*Real.sqrt (Outer.energyPrice ρ)+128*|J|
  let D := physicalFactor q B J ρ
  let E := (Real.exp 1)^2
  filter_upwards [all_layer_control (W := W) q B hb,
    grows.eventually (eventually_ge_atTop (16:ℝ)),grows.eventually (eventually_ge_atTop (Real.exp 1)),
    grows.eventually (eventually_ge_atTop (100*(16*B*E*D^2+8*E*C*D))),
    all_bill_weighted W m B hb (C := |B| *E) (by unfold E; positivity) 52] with N hN h₁ h₂ h₃ h₄
  intro u A θ s w h hp p hq j hj σ L ht ha
  have hn := zero_lt_one.trans p.positive
  obtain ⟨hl,hu⟩ := Plate.limits hp (hn.le.trans p.low)
  have hg : 0 < w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1 ▸ h.data.g_positive
  have ht' : 0 < σ^2 := sq_pos_of_pos (p.pos (Nat.zero_le _))
  have hs := small p hl hu h₁ h₂ hg hq
  obtain ⟨h₀,hc⟩ := h.physical_lift hp p hs hq rfl (hN h p.low hl ht' j hj.le)
  have he' : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
  have hU := h.noise_control hp p.positive.le h.data.g_positive (by rwa [he'])
  rw [← fifty hn] at hU
  have he : 0 ≤ E := sq_nonneg _
  have hB := (s.start 0).hb
  have hT := h.shot_ratio hp p
  have hq' := noise_arithmetic h.data.i.positive hs.unit ht' hB.le he h.startCost_nn h₀
    hT hU hc h₃
  have hh : σ^2*(B/h.data.i.ε^2)*root N^50 ≤ |B| *E*root N^52 := by
    calc
      _ = B*(σ^2/h.data.i.ε^2)*root N^50 := by ring
      _ ≤ |B| *(E*root N^2)*root N^50 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) hT
          (by positivity) (abs_nonneg _)) (by positivity)
      _ = _ := by ring
  have hi := (mul_le_mul_of_nonneg_left hh (integral_nonneg (μ := ν₀)
    (h.totalBill_nn σ j))).trans (h₄ h p j hj ht ha)
  rw [add_mul,mul_assoc (∫ z, h.totalBill σ j z ∂ν₀)]
  exact (add_le_add hq' hi).trans_eq (by norm_num)


theorem segment_matrix_small (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {u : Icc (0:ℝ) 1} {A θ : ℝ} {s : Gauge W (segment φ ψ u.val u.property) m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ → w.2.1.2.1^2*N ≤ 64 →
    ∀ j < s.grid.k, let σ := Tangent.Radii.radius N A θ 0
                    let L := h.liftCost j (Real.exp (-b*A)) (σ^2)
                    let D := h.fieldCost j (Real.exp (-b*A)) (σ^2)
                    s.grid.t j ≤ σ^2 → h.Activation j (Real.exp (-b*A)) →
                    4096*L+1600000*σ^2*D*L +
                      (∫ z, h.totalBill σ j z ∂ν₀) * (σ^2*s.reserve) ≤ 1/100 := by
  let ρ := segment φ ψ 0 ⟨le_rfl,zero_le_one⟩
  let C := 1600*liftFactor q B^9*(8*Real.sqrt (Outer.energyPrice ρ)+128*|J|+1)
  let d := liftFactor q B
  let b₀ := 2*((q.setup.potential+1)*|startFactor B|)
  have hp' := q.setup.bound
  filter_upwards [all_layer_control (W := W) q B hb,
    grows.eventually (eventually_ge_atTop (16:ℝ)),grows.eventually (eventually_ge_atTop (Real.exp 1)),
    grows.eventually (eventually_ge_atTop (2000000000*C)),
    grows.eventually (eventually_ge_atTop (d*C)),
    all_bill_weighted W m B hb (C := b₀) (by unfold b₀; positivity) 2] with N hN h₁ h₂ h₃ h₄ h₅
  intro u A θ s w h hp p hq j hj σ L D hσ ha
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
end