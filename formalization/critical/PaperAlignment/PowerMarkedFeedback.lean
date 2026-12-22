import PaperAlignment.PowerMarkedSensitivity
import Critical.AnnulusFreeGradientTwinRule
import Critical.AnnulusFreeGradientStablePairSurvey

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedFeedbackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2900000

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

structure FeedbackSample (h : s.Room w) {k : ℕ} (ht : k ≤ s.grid.k) (n J : ℕ) (z : ℕ → Ω)
    (K γ c C ξ κ N : ℝ) : Prop where
  tight : h.TightAt ht z J K γ c C ξ
  safe : z ∈ h.safe k
  moments : h.FullMoments k z κ (probeMoment N 1 J)
  resolved : h.Resolved n k z
  energy : h.EnergyBound (coord n) k (w.2.1.2.1*gradientSize N 1) z
  formula : h.Expresses (coord n) k z

theorem feedback_marked_local (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    (K : ℝ) (J : ℕ) (hγ : 0 < γ) (hc : 0 < c) (hC : 0 ≤ C) (hξ : 22 ≤ ξ)
    (hH : 0 ≤ H) (hk : 0 < κ) (hκ : 2*κ*m.C ≤ 1) (hm : 0 < m.C) :
    ∀ᶠ N in atTop, ∀ {A : ℝ}, N ≤ A → ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (ht : k ≤ s.grid.k), A ≤ -w.1 → 1 ≤ w.2.1.2.1*A →
      ∀ {n : ℕ} {z z' : ℕ → Ω},
      h.FeedbackSample ht n J z K γ c C ξ κ N →
      h.FeedbackSample ht n J z' K γ c C ξ κ N →
      ∀ {x : UnitTorus} {R r ε : ℝ}, 0 < r → r ≤ 1/2 → Real.sqrt (s.grid.t k) ≤ r →
      0 ≤ R → Real.exp (-(κ/8)*(R/r)) ≤ ε → ε ≤ 1/N^12 →
      2*|K| * H ≤ Real.exp (6*(κ/8)*(R/r)) →
      Real.exp (6*(κ/8)*(R/r)) ≤ Real.exp ((ξ-21)*A) →
      (∀ {i} (hi : i < s.grid.k), i < k → ∀ y, dist y x ≤ 2*R →
        h.ProbeClose hi z z' y H (Real.exp (6*(κ/8)*(R/r)))) →
      ∀ d : Directions n, h.gradientNearby n k z z' d x
        (ε*(w.2.1.2.1*gradientSize N 1)) R := by
  let δ := min (min 1 (κ*m.C/4)) (min γ c)
  have hd : 0 < δ := lt_min (lt_min zero_lt_one (by positivity)) (lt_min hγ hc)
  have h₁ : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : 4*δ ≤ κ*m.C := by
    have hh : δ ≤ κ*m.C/4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [hh]
  have h₃ : δ ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : δ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨G,hG⟩ := pair_differential ψ_smooth 2
  obtain ⟨L,hL⟩ := family.probe_differential (K^2/(10*q.setup.δ))
  have hk' : 0 < 2*κ := by positivity
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp
    ((plane_universal (W:=W) (B:=B) φ m).and
    ((link_reserve (W:=W) (φ:=φ) (B:=B) m hk C hd h₃ h₂).and
    ((ready_pair (W:=W) (B:=B) φ m hc).and (eventually_ge_atTop (8*κ)))))
  filter_upwards [eventually_ge_atTop A₀,twin_prices q hk' C H (zero_le_one.trans hG.positive) hL.nonneg J
    zero_lt_one le_rfl,charge_power m hk C J zero_lt_one le_rfl (κ/8),
    eventually_ge_atTop (2:ℝ)] with N hA hp' hch hn A hna s w h k ht hw hga n z z' a b x R r ε hr hu hs hR hε he hl hU hclose d
  obtain ⟨hc₁,hc₂,hp,hA'⟩ := h₀ A (hA.trans hna)
  have ha := nonneg_of_mul_nonneg_left (zero_le_one.trans hga) s.pos
  have hN : 1 ≤ N := by linarith only [hn]
  have hD : gradientSize N 1 ≤ N := by
    unfold gradientSize localCap
    exact (Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (1:ℝ)/8/512 ≤ 1)).trans_eq (Real.rpow_one N)
  have hD' : 1 ≤ gradientSize N 1 := Real.one_le_rpow hN (by norm_num : (0:ℝ) ≤ 1/8/512)
  have hcost := hc₁ h hw (coord n) (coord_le _) K a.tight.1
  have hbase := Real.one_le_exp_iff.mpr (show 0 ≤ 6*(κ/8)*(R/r) by positivity)
  have hm := a.tight.local_change_wide b.tight hp hga hcost hC hξ hc hG hL hH hk'
    (zero_le_one.trans hp'.1) (zero_le_one.trans hN) hp'.2 (hs.trans hu) a.safe b.safe
    a.moments b.moments a.resolved b.resolved b.energy (mul_le_mul_of_nonneg_left hD ha)
    hbase hl hU rfl hclose d
  obtain ⟨hZ,hz,he',_⟩ := hch
  have hb := hc₂ (J:=J) ht hZ (hz.trans hna) (he'.trans hna)
  have hs₀ := a.tight.linked b.tight hcost hC hξ (hp (s:=s)).heat hk hκ hA' hd.le h₄ h₁ hZ
    (hs.trans hu) a.moments
  have hm' := hb.local_moved ht a.tight.2.1.active.1 a.resolved b.resolved hs₀ ha
    (mul_nonneg ha (zero_le_one.trans hD')) (mul_le_mul_of_nonneg_left hD ha) a.energy b.energy
    hn he' hr hR (hε.trans he) hm
  have hN' := zero_lt_one.trans_le hN
  refine hb.nearby (a:=κ/8) (I:=w.2.1.2.1/N) ht a.tight.2.1.active.1
    a.resolved b.resolved hs₀ hr ?_ (by positivity) (by positivity) ?_ hε x d hm'
  · rw [abs_of_pos (by positivity : 0 < 4*(κ/8))]
    linarith only [mul_le_mul_of_nonneg_left hs hk.le,mul_pos hk hr]
  · exact (mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ w.2.1.2.1/N)).trans
      ((le_of_eq (show N*(w.2.1.2.1/N) = w.2.1.2.1 by field_simp)).trans
        (le_mul_of_one_le_right ha hD'))

end Room
end Gauge
end Critical.Shield.Method.Vary

