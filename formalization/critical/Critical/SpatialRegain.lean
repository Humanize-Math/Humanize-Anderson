import Critical.SpatialRecover

/-! Reconstruction for every step, including the first one where
the observation width may exceed the final physical radius. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}

def gain (o : Optic Z β) (ξ : ℝ) := recCost o + convertCost ξ o.ξ

theorem gain_nn (o : Optic Z β) (hβ : 0 < β) (ξ : ℝ) : 0 ≤ gain o ξ :=
  add_nonneg (rec_nn o hβ) (convert_nn _ _)

def loss (q : Plan β) (n : ℝ) := 2/β * leak q n

theorem loss_nn (q : Plan β) (n : ℝ) : 0 ≤ loss q n :=
  mul_nonneg (div_nonneg (by norm_num) q.beta.le) (leak_nn q n)

structure Image (a : Course (Space Ω) m) (o : Optic (Space Ω) β)
    (u : UnitTorusL2) (w r A : ℝ) (U : UnitTorus → ℝ) : Prop where
  small : Small r
  bottom : a.τ ≤ r^2
  upper : r ≤ 2*w
  rhs : ∀ x, r^2*(A/w^2) ≤ U x
  heat : ∀ x, ∃ b, b*r ≤ o.ξ/3 ∧ ∀ᵐ y ∂ν, window b x y * ‖heat a.a (r^2/2) u y‖ ≤ U x

theorem regain {U : UnitTorus → ℝ} (h : Channel a W₀ j w M hG)
    (top : Top (a.pre j) z u w ξ A) (hi : 0 ≤ ξ) (hA : 0 ≤ A)
    (hδ : loss q (ticks a) ≤ 1/2)
    (img : Image a o u w r A U) (hT : ∀ x, U x ≤ T) :
    (∀ x, W x r o.ξ u ≤ r^2*(2*gain o ξ*T)) ∧
    (∀ x, W x r o.ξ u ≤ r^2*(gain o ξ*U x + loss q (ticks a)*(2*gain o ξ*T))) := by
  refine W_gain img.small o.hi.le (gain_nn o q.beta ξ) (loss_nn _ _) hδ U hT ?_
  intro L hL hl x
  have hn := (by positivity : 0 ≤ r^2*(A/w^2)).trans (img.rhs x)
  have he := mul_nonneg (loss_nn q (ticks a)) hL
  rcases le_total (r^2) (w^2) with hc|hc
  · obtain ⟨b,hb,hv⟩ := img.heat x
    refine (recover h img.small img.bottom hc top hA hL hl x hn (img.rhs x) hb hv).trans
      (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (sq_nonneg _))
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (convert_nn _ _)) hn
  · have hh : A ≤ U x := by
      have hw := h.pos
      exact (le_trans (le_of_eq (mul_div_cancel₀ A (sq_pos_of_pos hw).ne').symm)
        (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ A/w^2))).trans (img.rhs x)
    refine (W_convert img.small.pos img.small.unit h.pos
      (by linarith only [h.small.unit,h.pos]) img.upper hi o.hi
      (by positivity : 0 ≤ w^2*A) top.mass x).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul hc ((mul_le_mul (le_add_of_nonneg_left (rec_nn o q.beta)) hh hA
      (gain_nn o q.beta ξ)).trans (le_add_of_nonneg_right he))
      (mul_nonneg (convert_nn _ _) hA) (sq_nonneg _)

def transfer (o : Optic Z β) (ξ : ℝ) := 3 * Real.exp o.ξ * gain o ξ

theorem transfer_nn (o : Optic Z β) (hβ : 0 < β) (ξ : ℝ) : 0 ≤ transfer o ξ :=
  mul_nonneg (by positivity) (gain_nn o hβ ξ)

theorem shifted_value (o : Optic Z β) (hβ : 0 < β) (hs : Small s) (hr : Small r) (hl : s ≤ r)
    (hu : r^2 ≤ 3*s^2) (hξ : 0 ≤ v) (hh : o.η ≤ κ)
    (h : W x r o.ξ u ≤ r^2*(gain o ξ*v)) :
    W x s κ u ≤ s^2*(transfer o ξ*v) := by
  have hk := o.he.trans_le hh
  have hb := gain_nn o hβ ξ
  refine (W_slow hr hs hl o.hi hk (o.slow.trans (by linarith only [hh])) x u).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_right hu (mul_nonneg hb hξ))) (Real.exp_pos _).le).trans_eq ?_
  unfold transfer
  ring

end Critical.Shield.Spatial
