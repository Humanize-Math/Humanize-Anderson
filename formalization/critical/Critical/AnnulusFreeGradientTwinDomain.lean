import Critical.AnnulusFreeGradientTwinForms
import Critical.AnnulusFreeGradientTwinNearby
import Critical.AnnulusFreeGradientTwinSchur
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusTwinDomainInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator



open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {hj : j < s.grid.k} {F ρ : ℝ}


variable {h} {z' : ℕ → Ω} {U E : ℝ}


variable {L Y : ℝ}


variable {G : ℝ}


open Spatial.Fourth Tangent.FreeSum
variable {κ Z c H b D₁ : ℝ} {S : Set UnitTorus}

structure PairedOn (h : s.Room w) (hj : j < s.grid.k) (z z' : ℕ → Ω)
    (S : Set UnitTorus) (K M C F G L c κ Z H : ℝ) : Prop where
  gain : 0 ≤ pairedGain G L
  base : 1 ≤ c
  fee : 0 ≤ F
  sensor : ∀ x ∈ S, h.SensorPair hj z z' x K M C F G L c
  test : ∀ x ∈ S, ∀ y, dist y x ≤ r₁ → ∀ l, let f := (m.probes (r₁)).p l y
    BothTests (h.selected hj z f) (h.selected hj z' f) y κ (r₁) Z H c

theorem paired_on (hp : RateProbes s K) (hd : ProbeDifferential m (K^2/(δ₀)) L)
    (ha : PairDifferential ψ 2 G) (hz : h.FrozenClean j z) (hz' : h.FrozenClean j z')
    (p : h.Panel hj z M C F) (p' : h.Panel hj z' M C F)
    (hH : 0 ≤ H) (hc : 1 ≤ c) (hk : 2*|K| * H ≤ c) (hf : 4*c*F ≤ τ)
    (hu : ∀ x l, ScaledEighth (h.selected hj z ((m.probes (r₁)).p l x)) x κ (r₁) (Z*(r₁)^4))
    (hv : ∀ x l, ScaledEighth (h.selected hj z' ((m.probes (r₁)).p l x)) x κ (r₁) (Z*(r₁)^4))
    (hl : ∀ x ∈ S, h.ProbeClose hj z z' x H c) :
    h.PairedOn hj z z' S K M C F G L c κ Z H := by
  have hg := zero_le_one.trans ha.positive
  have hL := hd.nonneg
  refine ⟨by unfold pairedGain; positivity,hc,p.nonneg,
    fun x hx => (hl x hx).pair hp hd ha hz hz' p p' hH hc hk hf,?_⟩
  intro x hx y hy l f
  refine ⟨hu y l,hv y l,?_⟩
  rw [Real.sq_sqrt (s.grid.pos _).le]
  exact (hl x hx).compare y hy l

variable (p : h.PairedOn hj z z' S K M C F G L c κ Z H)
include p

theorem PairedOn.seed (hk : 0 < κ) (hz : 0 ≤ Z) (hS : MeasurableSet S) (Q : C(UnitTorus,ℝ)) :
    c*restricted S (h.frozenRate j z 0 (perturbing Q)-h.frozenRate j z' 0 (perturbing Q)) ≤
      pairedGain G L * (Real.exp κ * seedPairUnit hk H Z) *
        Real.sqrt (decayVolume hk) * τ * Spatial.Gate.energy Q +
      pairedGain G L * (c*(‖perturbing Q‖*F)) := by
  have ht := s.grid.pos (j+1)
  have he := Real.sqrt_pos.mpr ht
  have hg := p.gain
  have hc := zero_le_one.trans p.base
  have hf := p.fee
  have hu := seedPairUnit_nonneg hk H hz
  conv_rhs => rw [← Real.sq_sqrt ht.le]
  refine twin_schur hk he hS hc (by positivity) (by positivity) _ _ ?_
  intro x hx
  have hw := Spatial.Fourth.bill_nn κ (r₁) x Q
  have hU : 0 ≤ Real.exp κ * weightedEnergy κ (r₁) x Q * seedPairUnit hk H Z := by positivity
  rw [ContinuousMap.sub_apply]
  refine ((p.sensor x hx).response _ hU (fun y hy l =>
    (p.test x hx y hy l).seed hj hk hz p.base hy Q)).trans_eq ?_
  ring

theorem PairedOn.layer (hi : i < j) (hk : 0 < κ) (hr : r₁ ≤ 1/2)
    (hb : 1 ≤ b) (hC : 0 ≤ D₁) (hz : 0 ≤ Z)
    (ha : ThinPrefix s.grid (fun i => h.frozenMask i z') (j+1) (b+2) D₁)
    (hS : MeasurableSet S) (Q : C(UnitTorus,ℝ)) (hQ : ∀ y, h.frozenMask i z' y = 0 → Q y = 0) :
    c*restricted S (h.frozenRate j z 0 (s.update i Q)-h.frozenRate j z' 0 (s.update i Q)) ≤
      pairedGain G L * (Real.exp κ * layerUnit hk D₁ H Z) *
        Real.sqrt (decayVolume hk) * τ * (priceAt s i * Spatial.Gate.energy Q) *
          Real.sqrt (scaleFraction s i j + 1/b) +
      pairedGain G L * (c*(‖s.update i Q‖*F)) := by
  have ht := s.grid.pos (j+1)
  have he := Real.sqrt_pos.mpr ht
  have hg := p.gain
  have hc := zero_le_one.trans p.base
  have hf := p.fee
  have hu := layerUnit_nonneg hk D₁ H hz
  have hp : 0 ≤ priceAt s i := div_nonneg q.setup.nonneg (s.grid.pos _).le
  let V := layerUnit hk D₁ H Z * Real.sqrt (scaleFraction s i j + 1/b)
  have hV : 0 ≤ V := by unfold V; positivity
  let D := pairedGain G L * (priceAt s i * Real.exp κ * V)
  have hd : 0 ≤ D := by unfold D;positivity
  refine le_trans (twin_schur hk he hS hc hd (by positivity :
    0 ≤ pairedGain G L * (c*(‖s.update i Q‖*F))) Q _ ?_) (le_of_eq ?_)
  · intro x hx
    have hw := Spatial.Fourth.bill_nn κ (r₁) x Q
    have hU : 0 ≤ priceAt s i * (Real.exp κ * weightedEnergy κ (r₁) x Q) * V := by positivity
    rw [ContinuousMap.sub_apply]
    refine ((p.sensor x hx).response _ hU (fun y hy l =>
      (p.test x hx y hy l).layer hi hj hk hr hb hC hz p.base ha hy Q hQ)).trans_eq ?_
    unfold D
    ring
  · rw [Real.sq_sqrt ht.le]
    unfold D V
    ring

end Room
end Gauge
end Critical.Shield.Method.Vary
