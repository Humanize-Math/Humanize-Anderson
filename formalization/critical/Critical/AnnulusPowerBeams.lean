import Critical.AnnulusPowerScale

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ordinaryApertureChargesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem beam_charges16 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (K : ℝ)
    (n : ℕ) (hγ : 0 < γ) (hc : 0 < c) (hC : 0 ≤ C) (hξ : 22 ≤ ξ)
    (hk : 0 < κ) (hκ : 2*κ*m.C ≤ 1) (hm : 0 < m.C) {θ : ℝ} (hθ : 0 < θ) (hu : θ ≤ 1) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (ht : k ≤ s.grid.k), A ≤ -w.1 → 1 ≤ w.2.1.2.1 * A →
      ∀ n₀ : ℕ, k < n₀ →
      ∀ᵐ z ∂ν₀, z ∈ h.safe k → h.TightAt ht z n K γ c C ξ →
        h.FullMoments k z κ (probeMoment A θ n) →
        ∀ {d r : ℝ}, 1 ≤ d → 0 < r → r ≤ 1/2 → Real.sqrt (s.grid.t k) ≤ r →
          h.data.i.ε * φ.radius ≤ d*r →
          (∃ d : ℝ, 1 ≤ d ∧ (k:ℝ) ≤ d ∧
              ThinPrefix s.grid (fun i => h.frozenMask i z) k (d+2) C) ∧
          h.EnergyBound (coord n₀) k (w.2.1.2.1*gradientSize A θ) z ∧
          ∀ L : ℝ, h.beamLedger n₀ k z (κ/d/8) r (w.2.1.2.1*gradientSize A θ) L := by
  let δ := min (min 1 (κ*m.C/4)) (min γ c)
  have hd : 0 < δ := lt_min (lt_min zero_lt_one (by positivity)) (lt_min hγ hc)
  have h₁ : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : 4*δ ≤ κ*m.C := by
    have hh : δ ≤ κ*m.C/4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [hh]
  have h₃ : δ ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : δ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [plane_universal (W:=W) (B:=B) φ m,link_reserve (W:=W) (φ:=φ) (B:=B) m hk C hd h₃ h₂,
    charge_power m hk C n hθ hu (κ/8),eventually_ge_atTop (1:ℝ),
    cube_allowance hc q.setup.loss.K,eventually_ge_atTop (2*periodHeat4Real_uniform.choose),
    eventually_ge_atTop (sizeRate φ + sizeRate m.d.φ),eventually_ge_atTop (responseGain m),
    eventually_ge_atTop (8*κ)] with A hc₁ hc₂ hp hn hb₀ hA hL hR hA' s w h k hgrid hw hga n₀ hi
  letI : NeZero n₀ := ⟨Nat.ne_of_gt ((Nat.zero_le k).trans_lt hi)⟩
  obtain ⟨hZ,hz,he,hpb⟩ := hp
  have hb := hc₂ (J:=n) hgrid hZ hz he
  have hcount : (k:ℝ) ≤ Real.exp (c*A) := by
    refine le_trans ((Nat.cast_le.mpr hgrid).trans s.grid.count) (le_trans ?_ hb₀)
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hn (by decide)) q.setup.loss.pos.le
  filter_upwards [h.resolved_safe n₀ hgrid] with z hres
  intro hs hpre hmol d r h₀ hr hu ht hε
  have hcost := hc₁ h hw (coord n₀) (coord_le _) K hpre.1
  have hr' : r ≤ d*r := le_mul_of_one_le_left hr.le h₀
  have hf (L : ℝ) := hpre.rates hga hcost hC hξ hA hL hR hk hκ hA' h₄ h₁ le_rfl
    hZ hpb hb (ht.trans hu) (hr.trans_le hr') (by linarith only [ht,hr,hr']) hε
    hi (hres hs) hmol L
  obtain ⟨d₀,hd₀,hb₀,hthin⟩ := hpre.2.2
  exact ⟨⟨d₀,hd₀,hcount.trans hb₀,hthin⟩,(hf 0).1,fun L => h.beam_shift16 (hf L).2⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
