import Critical.AnnulusFreeGradientLinked
import Critical.AnnulusFreeGradientJump
import Critical.AnnulusFreeGradientBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent.Cylindrical.Channel


open Shot Board
variable {γ c ξ : ℝ}

/-- At every admissible scale in a fixed sample, the price of the
full directional row follows solely from primal solution moments. -/
theorem directional_rows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (K : ℝ)
    (n : ℕ) (hγ : 0 < γ) (hc : 0 < c) (hC : 0 ≤ C) (hξ : 22 ≤ ξ)
    (hk : 0 < κ) (hκ : 2*κ*m.C ≤ 1) (hm : 0 < m.C) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (ht : k ≤ s.grid.k), A ≤ -w.1 → w.2.1.2.1 ≤ 1 → 1 ≤ w.2.1.2.1 * A →
      ∀ n₀ : ℕ, k < n₀ →
      ∀ᵐ z ∂ν₀, z ∈ h.safe k → h.TightAt ht z n K γ c C ξ →
        h.FullMoments k z κ (probeMoment A 1 n) →
        ∀ (a : Contact (ℕ → Ω) β) (r : ℝ), 0 < r → r ≤ 1/2 → a.S = r^2 →
          Real.sqrt (s.grid.t k) ≤ r →
          (∀ x, ScaledEighth (column a z (show 0 < a.S/16 by linarith only [a.positive]) x)
            x (4*κ) r (gradientSize A 1)) →
          ∀ d p, ‖Reading.jump a z (h.jointRate (coord n₀) k z d) p‖ ≤ A^3 * ‖d‖ := by
  let δ := min (min 1 (κ*m.C/4)) (min γ c)
  have hd : 0 < δ := lt_min (lt_min zero_lt_one (by positivity)) (lt_min hγ hc)
  have h₁ : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : 4*δ ≤ κ*m.C := by
    have hh : δ ≤ κ*m.C/4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [hh]
  have h₃ : δ ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : δ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [plane_universal (W:=W) (B:=B) φ m,link_reserve (W:=W) (φ:=φ) (B:=B) m hk C hd h₃ h₂,
    charge_power m hk C n zero_lt_one le_rfl (κ/8),gradient_budget q.setup φ hk zero_lt_one C 0,
    cube_allowance hc q.setup.loss.K,eventually_ge_atTop (2*periodHeat4Real_uniform.choose),
    eventually_ge_atTop (sizeRate φ + sizeRate m.d.φ),eventually_ge_atTop (responseGain m),
    eventually_ge_atTop (8*κ)] with A hc₁ hc₂ hp hn hb₀ hA hL hR hA' s w h k hgrid hw hone hga n₀ hi
  letI : NeZero n₀ := ⟨Nat.ne_of_gt ((Nat.zero_le k).trans_lt hi)⟩
  have hn' := s.pos
  have hg := nonneg_of_mul_nonneg_left (zero_le_one.trans hga) hn'
  obtain ⟨hZ,hz,he,hpb⟩ := hp
  obtain ⟨ha,_,_,hD,_,hcol,_,_⟩ := hn
  have hD' : gradientSize A 1 ≤ A := by
    unfold gradientSize localCap
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [ha] : (1:ℝ) ≤ A)
      (by norm_num : (1:ℝ)/8/512 ≤ 1)).trans_eq (Real.rpow_one A)
  have hpow := (mul_le_of_le_one_left (pow_nonneg hD 3) hone).trans (pow_le_pow_left₀ hD hD' 3)
  have hb := hc₂ (J:=n) hgrid hZ hz he
  have hcount : (k:ℝ) ≤ Real.exp (c*A) := by
    refine le_trans ((Nat.cast_le.mpr hgrid).trans s.grid.count) (le_trans ?_ hb₀)
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith only [ha]) (by decide)) q.setup.loss.pos.le
  filter_upwards [h.resolved_safe n₀ hgrid,h.jump_bound n₀ hgrid] with z hres hjump
  intro hs hpre hmol a r hr hu htime ht hcolumn
  have hcost := hc₁ h hw (coord n₀) (coord_le _) K hpre.1
  have hbound := hpre.rates hga hcost hC hξ hA hL hR hk hκ hA' h₄ h₁ le_rfl
    hZ hpb hb (ht.trans hu) (r:=max 1 (h.data.i.ε * φ.radius))
    (zero_lt_one.trans_le (le_max_left _ _))
    (by linarith only [ht,hu,le_max_left (1:ℝ) (h.data.i.ε * φ.radius)])
    (le_max_right _ _) hi (hres hs) hmol 0
  have h₅ := hjump hs a hk hr hu htime (ht.trans (by linarith only [hr]))
    (Real.one_le_exp_iff.mpr (mul_nonneg hc.le s.pos.le)) hcount hC hD hD (pow_nonneg hD 3)
    hcol hg hpre.thin_band hbound.1 hcolumn
  exact fun d p => (h₅ d p).trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))

end Room
end Gauge
end Critical.Shield.Method.Vary
