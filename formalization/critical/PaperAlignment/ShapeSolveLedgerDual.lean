import Critical.TangentQuarticLedger
import PaperAlignment.ShapeSolveCoord

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance solveDualLedgerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance solveDualLedgerSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveDualLedgerBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

set_option Elab.async false
open Shot


open Spatial.Gate Channel
local notation "Shape" => Set.Icc (0:ℝ) 1

theorem shape_combined_universal (φ ψ : UnitTorusMollifier) (m : Method q.setup)
     :
    ∀ᶠ A in atTop, ∀ {r : Shape} {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ r.val r.property) m B A} {w : Input} (h : s.Room w),
      A/2 ≤ -w.1 →
      ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H], ∀ π : ℕ → H →L[ℝ] RealTorusL2,
      (∀ i, ‖π i‖ ≤ 1) → ∀ j ≤ s.grid.k,
      (motionBudget s : ℝ) * ‖h.combined π j‖ ≤ (β/2)^2 * Shot.speed m A := by
  have hb := sq_pos_of_pos (half_pos q.beta)
  let R := sizeRate (TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) + sizeRate m.d.φ
  have hr : 0 ≤ R := add_nonneg (sizeRate_nn (TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩)) (sizeRate_nn m.d.φ)
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (responseRate m * R / (β/2)^2)),
    ShapeGauges.shape_channels_rate (W:=W) (B:=B) φ ψ m] with A ha he hq
  intro r s w h hc H _ _ π hp j hj
  have hu : ‖h.combined π j‖ ≤ R*Real.exp (6*A) :=
    h.combined_bound j π hp (mul_nonneg hr (Real.exp_pos _).le) (hq h hc j hj)
  refine (mul_le_mul (motion_rate s ha) hu (norm_nonneg (h.combined π j))
    (mul_nonneg (Real.exp_pos _).le (responseRate_nn m))).trans ?_
  calc
    _ = responseRate m * R * Real.exp (historyExponent m*A + 6*A) := by
      rw [Real.exp_add];ring
    _ ≤ Real.exp A * (β/2)^2 * Real.exp (historyExponent m*A + 6*A) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp he) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_comm _ ((β/2)^2),mul_assoc,← Real.exp_add,Shot.speed]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [ha])) hb.le
theorem shape_plane_universal (φ ψ : UnitTorusMollifier) (m : Method q.setup)
     :
    ∀ᶠ A in atTop, ∀ {r : Shape} {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ r.val r.property) m B A} {w : Input} (h : s.Room w),
      A ≤ -w.1 →
      ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H], ∀ π : ℕ → H →L[ℝ] RealTorusL2, (∀ i, ‖π i‖ ≤ 1) →
      ∀ K, RateProbes s K →
      h.PlaneCost π K (amplitudeRate (TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) m A) (transportRate m A) (Real.exp (6*A)) := by
  filter_upwards [ShapeGauges.shape_channels_rate (W:=W) (B:=B) φ ψ m, 
    shape_combined_universal (W:=W) (B:=B) φ ψ m,
    ShapeGauges.shape_account W φ ψ m B, eventually_ge_atTop (1:ℝ)] with A hL hd ha h₁
  intro r s w h hA H _ _ π hπ K hp
  have hε : A/2 ≤ -w.1 := by linarith only [s.pos,hA]
  have hf : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast ((Nat.one_le_floor_iff A).mpr h₁)
  refine ⟨hp,hf,?_,?_,?_,hπ,hL h hε,hd h hε π hπ⟩
  · have hh := sizeRate_nn (TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩)
    have hg := sizeRate_nn m.d.φ
    unfold amplitudeRate transportRate Shot.speed
    exact ⟨by positivity,by positivity, by positivity⟩
  · rw [← (show h.data.g = w.2.1.2.1 by rw [data,(values _ _ h.inside).2.1])]
    rw [abs_of_nonneg ((div_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)).trans h.coupling_min)]
    exact h.coupling_max
  · refine (ha r s).start.trans_eq ?_
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf


namespace PlaneCost

theorem shape_power_limits (φ ψ : UnitTorusMollifier) (m : Method q.setup) (K : ℝ)
    {r θ : ℝ} (hr : 0 < r) (ht : historyExponent m + 22 ≤ θ) :
    ∀ᶠ A in atTop, ∀ {v : Shape} {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ v.val v.property) m B A} {w : Input}, s.Room w →
      ∀ k ≤ s.grid.k, Allowance s (Real.exp (A^r)) (Real.exp (A^r)) K
        (amplitudeRate (TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) m A) (transportRate m A) (Real.exp (6*A)) (Real.exp (-θ*A)) k := by
  have he : Tendsto (fun A : ℝ => Real.exp (A^r)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop hr)
  filter_upwards [suppress_diverging (TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) m K he ht,eventually_ge_atTop (2:ℝ),power_cost 1 hr,
    power_cost q.setup.loss.K hr,he.eventually (eventually_ge_atTop 8),
    he.eventually (eventually_ge_atTop m.C),he.eventually (eventually_ge_atTop (responseGain m)),
    he.eventually (eventually_ge_atTop jitterRate),he.eventually (eventually_ge_atTop q.setup.M)]
    with A hs h₂ ha hk he hc hg hj hu v s w _ k hl
  have hw : Real.exp (A^r) ≤ Real.exp (A^r)^2 := by
    exact le_self_pow₀ (by linarith only [he]) (by decide)
  rw [one_mul] at ha
  exact ⟨he,Cap.init (by positivity) ((Nat.floor_le (by linarith only [h₂] : 0 ≤ A)).trans ha),
    Cap.init (by positivity) ((Nat.cast_le.mpr hl).trans (s.grid.count.trans hk)),
    Cap.init m.size.le hc,Cap.init (responseGain_nonneg _) hg,Cap.init jitter_nonneg hj,
    Cap.init q.setup.nonneg hu,⟨(Real.exp_pos _).le,hw⟩,
    Cap.init (by positivity) (Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hw⟩),
    hs.1,hs.2.1,hs.2.2.1,hs.2.2.2⟩

end PlaneCost

theorem shape_dual_ledger (φ ψ : UnitTorusMollifier) (m : Method q.setup) (K : ℝ)
    {ε γ θ : ℝ} (hε : 0 < ε) (h₁ : ε ≤ 1) (hγ : 0 < γ)
    (ht : historyExponent m + 22 ≤ θ) (J : ℕ) :
    ∀ᶠ A in atTop, ∀ {v : Shape} {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ v.val v.property) m B A} {w : Input} (h : s.Room w), A ≤ -w.1 →
      ∀ {k : ℕ} (hk : k ≤ s.grid.k) (_hp : RateProbes s K) {q₀ : ℝ}, 1 ≤ q₀ →
      ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
        (π : ℕ → H →L[ℝ] RealTorusL2), (∀ i, ‖π i‖ ≤ 1) →
      ∀ᵐ z ∂ν₀, h.frozenGood k z → h.ActivePrefix z k J q₀ (Real.exp (-γ*A)) →
        (∀ j, ∀ hj : j < k, h.DualPanel (hj.trans_le hk) z A
          (Real.exp (A^(ε/2))) (Real.exp (γ/4*A)) (Real.exp (-θ*A))) →
        h.EnergyBound π k (Real.exp (A^ε)) z := by
  let d := (PlaneCost.degree J : ℝ)
  have he := tendsto_rpow_atTop (half_pos hε)
  filter_upwards [shape_plane_universal (W:=W) (B:=B) φ ψ m,
    PlaneCost.shape_power_limits (W:=W) (B:=B) φ ψ m K (half_pos hε) ht,
    eventually_ge_atTop (1:ℝ),he.eventually (eventually_ge_atTop d),
    he.eventually (eventually_ge_atTop (d/(γ/2)))] with A hc ha ho hd hd'
  intro v s w h hA k hk hp q₀ hq H _ _ π hπ
  have hn := s.pos
  have hx : A^(ε/2)*A^(ε/2) = A^ε := by
    rw [← Real.rpow_add hn,add_halves]
  have hy : d*(A^(ε/2)/A) ≤ γ/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hn]
    refine (mul_le_mul_of_nonneg_right ((div_le_iff₀' (half_pos hγ)).mp hd') (by positivity)).trans ?_
    rw [mul_assoc,hx]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le ho h₁) (half_pos hγ).le
  have hz : d*(A^(ε/2)/A) ≤ A^ε/A := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq hx) hn.le
  have hab := ha h k hk
  rw [← div_mul_cancel₀ (A^(ε/2)) hn.ne'] at hab
  have hl := (hab.fee_le J hy).1
  have hu := hab.ledger_cost J hz
  rw [div_mul_cancel₀ _ hn.ne'] at hl
  rw [div_mul_cancel₀ _ hn.ne', div_mul_cancel₀ _ hn.ne'] at hu
  have hs : Real.exp (γ/4*A)^2*Real.exp (-γ*A) ≤ Real.exp (-(γ/2)*A) := by
    rw [sq,← Real.exp_add,← Real.exp_add]; exact le_of_eq (by congr 1;ring)
  exact (hc h hA π hπ K hp).short_ledger hk hq (Real.exp_pos _).le (Real.exp_pos _).le hs
    (Real.exp_pos _).le hl hu
    (M:=A) (F:=Real.exp (-θ*A))

end Room
end Gauge
end Critical.Shield.Method.Vary
