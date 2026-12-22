import PaperAlignment.PowerMarkedFactor
import PaperAlignment.PowerMarkedFar
import Critical.AnnulusFreeGradientTwinRaw

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedApplyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 4200000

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

open Shot Screen.CutHeat Tangent.Cylindrical.Channel
variable {γ c δ θ ξ : ℝ} {n : ℕ} {h}



open Metric Tangent.Cylindrical.Local
variable {G H Z : ℝ}

open Shot.Backheat Board


open Alarm.OffBall.Collar
open private bounded_pair from PaperAlignment.PowerGradientRiesz

local notation "Atom" => UnitTorus × UnitTorus

def ComparedAt (h : s.Room w) {t : ℝ} (y : MarkSite s t) (z z' : ℕ → Ω)
    (κ K₀ χ : ℝ) : Prop :=
  let a := h.contact y.bound y.arc
  let r := Real.exp t
  ∀ (p : Atom) (M : ℝ), 0 ≤ M → dist p.1 p.2 ≤ M*r/8 →
    h.sharedTape y.k z z' p.1 (M*r) →
    ∀ e : ℂ →L[ℝ] ℝ, ‖e‖ ≤ 1 →
      ‖h.markedGradient y.k z a p e - h.markedGradient y.k z' a p e‖ ≤
        w.2.1.2.1*A^χ*Real.exp (-(κ/64*M)) + Real.exp (-K₀*A)

private theorem compare_at {t K₀ χ : ℝ} {y : MarkSite s t}
    (hg : 0 ≤ w.2.1.2.1)
    (he : ∀ (p : Atom) (M : ℝ), 0 ≤ M → dist p.1 p.2 ≤ M*Real.exp t/8 →
      h.sharedTape y.k z z' p.1 (M*Real.exp t) →
      let a := h.contact y.bound y.arc
      ∀ d : Directions (y.k+1),
        ‖markedJump a z (h.jointRate (coord (y.k+1)) y.k z d) p -
          markedJump a z' (h.jointRate (coord (y.k+1)) y.k z' d) p‖ ≤
          finalFee κ K₀ A M χ w.2.1.2.1 * ‖d‖) :
    h.ComparedAt y z z' κ K₀ χ := by
  intro p M hm hx hs e hh
  let a := h.contact y.bound y.arc
  have hp := s.pos
  have hnn : 0 ≤ finalFee κ K₀ A M χ w.2.1.2.1 := by unfold finalFee;positivity
  let u := h.markedGradient y.k z a p e - h.markedGradient y.k z' a p e
  apply bounded_pair hnn
  rw [inner_sub_left,marked_pair,marked_pair,← map_sub,
    h.noise_rate y.bound (Nat.lt_succ_self _),h.noise_rate y.bound (Nat.lt_succ_self _) z']
  refine ((e.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hh)).trans ?_
  exact (he p M hm hx hs (firstSlots _ u)).trans
    (mul_le_mul_of_nonneg_left (firstSlots_norm _ _) hnn)

theorem comparison_rates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    (K K₀ : ℝ) (hK : 0 ≤ K₀) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (n : ℕ) {γ c C ξ κ θ χ : ℝ}, 0 < γ → 0 < c → 0 ≤ C →
      22 ≤ ξ → 6*(K₀+2) ≤ ξ-21 → 0 < κ → κ ≤ ρ → 0 < m.C → 2*κ*m.C ≤ 1 →
      0 < θ → θ ≤ 1/64 → 16*θ ≤ χ →
      ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
        (h : s.Room (-A,x,0)) {t : ℝ} (y : MarkSite s t), t ≤ -β*A →
        ∀ {J : ℝ}, Trajectory.Body.Safe β J A x →
        ∀ {z z' : ℕ → Ω},
        h.MatchedSample y n z K γ c C ξ κ (A^θ) →
        h.MatchedSample y n z' K γ c C ξ κ (A^θ) →
        h.ComparedAt y z z' κ K₀ χ := by
  obtain ⟨D,H,α,hD,hH,hα,hprobe⟩ := close_probes W φ m B family.profiles
  obtain ⟨T,η₀,hT,hη,hwin⟩ := marked_window W φ m B family.profiles
  refine ⟨min 1 (min η₀ (α/6)),by positivity,?_⟩
  intro n γ c C ξ κ θ χ hγ hc hC hξ hξ' hk hkl hm hκ ht hu hχ
  have hth : κ ≤ 1 := hkl.trans (min_le_left _ _)
  have hth' : κ ≤ η₀ := hkl.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hth'' : 6*κ ≤ α := by
    have := hkl.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [this]
  have hcase := feedback_marked_local W φ m B family K n hγ hc hC hξ hH.le hk hκ hm
  have hv := tendsto_rpow_atTop ht
  have hv' : Tendsto (fun v => gradientSize v 1) atTop atTop :=
    tendsto_rpow_atTop (show (0:ℝ) < 1/8/512 by norm_num)
  filter_upwards [hprobe,hwin,time_range ht hu hχ hK κ,hv.eventually hcase,
    hv.eventually (eventually_ge_atTop (Real.exp (8*D))),
    hv.eventually (eventually_ge_atTop (2*|K| * H)),hv.eventually (eventually_ge_atTop T),
    (hv'.comp hv).eventually (gradient_allowance_wide q.setup (by positivity : 0 < κ/8) C 0),
    cube_allowance hc q.setup.loss.K,eventually_ge_atTop (64:ℝ),
    eventually_ge_atTop (1/β),eventually_ge_atTop (2*Real.pi/β)]
    with A hp hw hr hfb hD' hH' hT' hprice hcube hA hb hπ s x h t y hy J hx z z' a b
  let N := A^θ
  have hN : 2 ≤ N := by unfold N; linarith only [hr.amount]
  have hgr : 1 ≤ gradientSize N 1 := Real.one_le_rpow
    (by linarith only [hN] : 1 ≤ N) (by norm_num : (0:ℝ) ≤ 1/8/512)
  have hg := pulse_strength hx hA
  have hg' := nonneg_of_mul_nonneg_left (zero_le_one.trans hg.2) s.pos
  have hβ : 1 ≤ β*A := by rw [mul_comm];exact (div_le_iff₀ q.beta).mp hb
  obtain ⟨hu₀,he,hu₂,_⟩ := h.mark_scale y.bound y.arc hy y.before hβ
  have hs₀ : Alarm.Thermal.Slender t := by
    refine ⟨by linarith only [hu₀],?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) (by positivity)) ?_
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    have hb' := (div_le_iff₀ q.beta).mp hπ
    linarith only [hb',Real.add_one_le_exp (β*A)]
  apply compare_at hg'
  intro p M hm hx hs a₀ d
  by_cases hN' : farCost κ K₀ A M < N
  · refine (norm_sub_le _ _).trans ((add_le_add (a.entire p d) (b.entire p d)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hr.short hg' hk hN') (norm_nonneg _)
  have hN' := le_of_not_gt hN'
  have ht := Real.exp_pos t
  let R := cropWidth κ K₀ A M (Real.exp t)
  have hf := hr.tests hk hth hth' hth'' hξ' hD' ht hm hN'
  have hh : h.sharedTape y.k z z' p.2 (3*R) :=
    matchOn.shrink hs (by rw [dist_comm];exact (add_le_add hx le_rfl).trans hf.shrink)
  have hclose {j : ℕ} (hj : j < s.grid.k) := hp h y.bound (a:=p.2) (b:=p.2) ht hu₂ hf.size
    (by rw [dist_self];exact div_nonneg hf.positive (by norm_num)) hf.select hh hj
  have ha := hfb hr.small h y.bound (by simp) hg.2 a.feedback b.feedback ht hu₀ hu₂
    hf.positive hf.decay hf.level (hH'.trans hf.probes) hf.ceiling hclose d
  have he' : (y.k:ℝ) ≤ Real.exp (c*A) := by
    refine le_trans ((Nat.cast_le.mpr y.bound).trans s.grid.count) (le_trans ?_ hcube)
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith only [hA] : 1 ≤ A) (by decide)) q.setup.loss.pos.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hr.long_fee hg' hg.1 hk hm) (norm_nonneg _))
  refine h.paired_marked_price y.bound ht hu₀ he
    (Real.one_le_exp_iff.mpr (mul_nonneg hc.le s.pos.le)) he' hC
    (hu₂.trans (le_mul_of_one_le_left ht.le (by norm_num))) hk hg' hgr hN hN' hf.decay
    a.feedback.energy b.feedback.energy a.feedback.tight.thin_band b.feedback.tight.thin_band
    a.feedback.formula b.feedback.formula a.profile b.profile ?_ ha hprice
  intro v hv
  have hv' : dist v p.1 ≤ M*Real.exp t/8 := by
    rcases (show v = p.1 ∨ v = p.2 from hv) with rfl | rfl
    · rw [dist_self];positivity
    · rw [dist_comm];exact hx
  exact hf.test (norm_nonneg _) ((hw h y hs₀ hm hv' hs).trans hT')

end Room
end Gauge
end Critical.Shield.Method.Vary

