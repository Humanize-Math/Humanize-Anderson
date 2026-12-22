import Critical.AnnulusFreeGradientStablePair

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradPairTotalsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
variable {z z' : ℕ → Ω}
set_option Elab.async false
variable {k J : ℕ} {C F q₀ ρ I T : ℝ}
open Spatial.Gate

open Spatial.Fourth Tangent.FreeSum
variable {κ r a : ℝ} {i : ℕ}
local notation "τ" => s.grid.t (j+1)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₁" => Real.sqrt (τ)

open Tangent.Cylindrical.Channel Tangent.Cylindrical.Local
variable {n : ℕ}

variable {h} {hk : 0 < κ}
local notation "active₀" => Spatial.Gate.Sparse (fun i => h.frozenMask i z) (diameterAt s) k J (rangeFactor s) q₀
local notation "G₀" => linkGain hk C
local notation "S₀" => scaleGain q (G₀) J

theorem LinkBudget.pair_coeff (p : LinkBudget s k J hk q₀ ρ C)
    (ht : k ≤ s.grid.k) (hj : j < k) :
    (∑ i ∈ Finset.range j, ((G₀)*scaleFraction s i j + (G₀)*ρ)) ≤ S₀ := by
  have hh := linkGain_nn hk p.cost
  have hb : 1 ≤ 1 + (G₀)*scaleBound q :=
    le_add_of_nonneg_right (mul_nonneg hh (scaleBound_pos q).le)
  have he : 1 + (G₀)*scaleBound q ≤ S₀ := le_self_pow₀ hb (Nat.succ_ne_zero _)
  have hd := mul_nonneg hh p.nonneg
  have hl : (j:ℝ)*((G₀)*ρ) ≤ 1 := by
    refine le_trans ?_ (p.reserve.trans (by norm_num : (1:ℝ)/2 ≤ 1))
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hj.le).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (hb.trans he))) hd
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    add_comm]
  exact (add_le_add hl (mul_le_mul_of_nonneg_left (fraction_sum s (hj.trans_le ht)) hh)).trans he

theorem LinkBudget.pair_entry (p : LinkBudget s k J hk q₀ ρ C)
    (ht : k ≤ s.grid.k) (hs : active₀) (hj : j < k) (hi : i < j)
    {Q : C(UnitTorus,ℝ)} (hl : h.LinkEntry z i j Q κ C ρ) (hQ : Spatial.Gate.energy Q ≤ I*σ₀) :
    Spatial.Gate.energy (h.fed z i j Q) ≤ ((G₀)*scaleFraction s i j + (G₀)*ρ)*(I*τ) := by
  have ht' := s.grid.pos (i+1)
  have hw (l : ℕ) (_hl : l < k) : 0 ≤ diameterAt s l := (s.grid.pos (l+1)).le
  have hu (l l' : ℕ) (hl : l < l') (hl' : l' < k) : diameterAt s l ≤ diameterAt s l' :=
    s.grid.increasing (Nat.succ_le_succ hl.le) (hl'.trans_le ht)
  have hd : 0 ≤ rangeFactor s := by have hm := m.size; unfold rangeFactor; positivity
  have he : h.feasible z q₀ (J+1) j = Set.univ := hs.closed p.long hd hw hu hj
  have ha : |(0:ℝ)| * (r₁) ≤ κ * 1 := by rw [abs_zero,zero_mul];positivity
  have hc := hl.layer (hj.trans_le ht) hi hk p.cost p.nonneg p.small p.ratios p.envelope
    zero_lt_one ha 0 J
  rw [he,restricted_all,zero_tilt,zero_tilt,zero_add] at hc
  have hb : Spatial.Gate.energy Q / σ₀ ≤ I := (div_le_iff₀ ht').mpr hQ
  have hh := linkGain_nn hk p.cost
  have hf : 0 ≤ scaleFraction s i j := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hr := (div_le_div_of_nonneg_right (restricted_le (h.feasible z q₀ J i) Q) ht'.le).trans hb
  rw [← mul_assoc,← div_le_iff₀ (s.grid.pos (j+1)),add_mul]
  exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left hr (mul_nonneg hh hf))
    (mul_le_mul_of_nonneg_left hb (mul_nonneg hh p.nonneg)))

end Room
end Gauge
end Critical.Shield.Method.Vary
