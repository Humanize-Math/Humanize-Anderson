import Critical.AnnulusFreeGradientTwinResult
import Critical.AnnulusFreeGradientTwinGrowth
import Critical.AnnulusFreeGradientMatched

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTwinChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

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

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)

namespace Room
open Shot.Backheat Board FreeSum
variable {κ γ c ξ H : ℝ} {k l : ℕ}

def TwinIngress (h : s.Room w) (hk : k ≤ s.grid.k)
    (n l : ℕ) (r K H γ c C ξ κ θ : ℝ) : Prop :=
  let Z := probeMoment A θ n
  let G := w.2.1.2.1*gradientSize A θ
  ∀ z, h.TightAt hk z n K γ c C ξ → z ∈ h.safe k →
    h.Resolved l k z → h.FullMoments k z κ Z →
    h.EnergyBound (coord l) k G z ∧ (∀ L, h.beamLedger l k z (κ/8) r G L) ∧
    ∀ z', h.TightAt hk z' n K γ c C ξ → z' ∈ h.safe k →
      h.Resolved l k z' → h.FullMoments k z' κ Z →
      ∀ x : UnitTorus, ∀ R : ℝ, 0 ≤ R →
        let b := Real.exp (6*(κ/8)*(R/r))
        Real.exp (-(κ/8)*(R/r)) ≤ 1/A^12 →
        1 ≤ b → 2*|K| * H ≤ b → b ≤ Real.exp A →
        (∀ {i} (hi : i < s.grid.k), i < k → ∀ y, dist y x ≤ 2*R →
          h.ProbeClose hi z z' y H b) →
        ∀ d : Directions l, h.gradientNearby l k z z' d x ((1/A^12)*G) R

theorem twin_ingress (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    (K : ℝ) (n : ℕ) (hγ : 0 < γ) (hc : 0 < c) (hC : 0 ≤ C) (hξ : 22 ≤ ξ)
    (hH : 0 ≤ H) (hk : 0 < κ) (hκ : 2*κ*m.C ≤ 1) (hm : 0 < m.C)
    (ht : 0 < θ) (hu : θ ≤ 1) :
    ∀ᶠ A in atTop, ∀ {w : Input} {s : Gauge W φ m B A} (h : s.Room w),
      A ≤ -w.1 → 1 ≤ w.2.1.2.1*A → ∀ {k l : ℕ} (hs : k ≤ s.grid.k), k < l →
      ∀ {r : ℝ}, 0 < r → Real.sqrt (s.grid.t k) ≤ 1/2 → Real.sqrt (s.grid.t k) ≤ 2*r →
      h.data.i.ε * φ.radius ≤ r → h.TwinIngress hs n l r K H γ c C ξ κ θ := by
  obtain ⟨G,hG⟩ := pair_differential ψ_smooth 2
  obtain ⟨L,hL⟩ := family.probe_differential (K^2/(10*q.setup.δ))
  have hk' : 0 < 2*κ := by positivity
  let δ := min (min 1 (κ*m.C/4)) (min γ c)
  have hd : 0 < δ := lt_min (lt_min zero_lt_one (by positivity)) (lt_min hγ hc)
  have h₁ : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : 4*δ ≤ κ*m.C := by
    have hh : δ ≤ κ*m.C/4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [hh]
  have h₃ : δ ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : δ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [plane_universal (W:=W) (B:=B) φ m,
    link_reserve (W:=W) (φ:=φ) (B:=B) m hk C hd h₃ h₂,
    ready_pair (W:=W) (B:=B) φ m hc,
    twin_prices q hk' C H (zero_le_one.trans hG.positive) hL.nonneg n ht hu,
    charge_power m hk C n ht hu (κ/8),eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (2*periodHeat4Real_uniform.choose),
    eventually_ge_atTop (sizeRate φ + sizeRate m.d.φ),eventually_ge_atTop (responseGain m),
    eventually_ge_atTop (8*κ)] with A hc₁ hc₂ hc₃ hprice hp ha hA hL' hR hA' w s h hP hga k l hs hi r hr hh hr' hε
  obtain ⟨hZ,hz,he,hpb⟩ := hp
  have hb := hc₂ (J:=n) hs hZ hz he
  have hg := nonneg_of_mul_nonneg_left (zero_le_one.trans hga) s.pos
  have hN : 1 ≤ A := by linarith only [ha]
  have hD : gradientSize A θ ≤ A := by
    unfold gradientSize localCap
    exact (Real.rpow_le_rpow_of_exponent_le hN
      (by linarith only [hu] : θ/8/512 ≤ 1)).trans_eq (Real.rpow_one A)
  have hD' : 0 ≤ gradientSize A θ := by
    unfold gradientSize localCap
    exact Real.rpow_nonneg s.pos.le _
  letI : NeZero l := ⟨((Nat.zero_le _).trans_lt hi).ne'⟩
  have hor (z : ℕ → Ω) (p : h.TightAt hs z n K γ c C ξ)
      (hm : h.FullMoments k z κ (probeMoment A θ n)) (hr₁ : h.Resolved l k z) (L : ℝ) :=
    p.rates hga (hc₁ h hP (coord l) (coord_le _) K p.1) hC hξ hA hL' hR
      hk hκ hA' h₄ h₁ le_rfl hZ hpb hb hh hr hr' hε hi hr₁ hm L
  unfold TwinIngress
  dsimp only
  intro z p h₀ hres hmol
  have henergy := (hor z p hmol hres 0).1
  refine ⟨henergy,fun L => (hor z p hmol hres L).2,?_⟩
  intro z' p' h₀' hres' hmol' x R hR₀ hcut hbase hl hcap hclose d
  have he' := (hor z' p' hmol' hres' 0).1
  have hcost := hc₁ h hP (coord l) (coord_le _) K p.1
  have hlocal := p.local_change p' hc₃ hga hcost hC hξ hc hG hL hH hk'
    (zero_le_one.trans hprice.1) (zero_le_one.trans hN) hprice.2 hh
    h₀ h₀' hmol hmol' hres hres' he' (mul_le_mul_of_nonneg_left hD hg)
    hbase hl hcap rfl hclose d
  have hw := p.linked p' hcost hC hξ hA hk hκ hA' hd.le h₄ h₁ hZ hh hmol
  have hv := hb.local_moved hs p.2.1.active.1 hres hres' hw hg (mul_nonneg hg hD')
    (mul_le_mul_of_nonneg_left hD hg) henergy he' ha he hr hR₀ hcut hlocal
  exact p.moved p' hcost hC hξ hA hk hκ hA' hd.le h₄ h₁ hZ hb hh hmol hres hres'
    hr hr' hN hg ht he hcut hv

end Room
end Gauge
end Critical.Shield.Method.Vary
