import Critical.AnnulusFreeCrudeJump
import Critical.AnnulusFreeGradientDimensions
import Critical.AnnulusFreeGradientRaw
import Critical.AnnulusFreeGradientBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeColumnsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance crudeColumnsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance crudeColumnsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

open Spatial.Fourth

/-- Only the single-sample column data at the observation scale are needed.
In particular there is no condition on later perturbations. -/
def JumpColumns (n k : ℕ) (z : ℕ → Ω) (a : Contact (ℕ → Ω) β) (κ r C G : ℝ) : Prop :=
  (∃ d : ℝ, 1 ≤ d ∧ (k:ℝ) ≤ d ∧
    ThinPrefix s.grid (fun l => h.frozenMask l z) k (d+2) C) ∧
  h.EnergyBound (coord n) k (w.2.1.2.1*G) z ∧
  h.beamLedger n k z (κ/8) r (w.2.1.2.1*G) (4*r) ∧
  ∀ x, ScaledEighth (column a z (show 0 < a.S/16 by linarith only [a.positive]) x)
    x (4*κ) r G

variable {h} {C : ℝ}

private theorem local_scale_eighth {u : UnitTorusL2} {x : UnitTorus} {κ' r Z : ℝ}
    (hu : Room.ScaledEighth u x κ r Z) (hr : 0 < r) (hk : κ' ≤ κ) :
    Room.ScaledEighth u x κ' r Z := by
  obtain ⟨hm,hc⟩ := hu
  have he : ∀ᵐ y ∂(volume : Measure UnitTorus),
      ‖weightedColumn (2*κ') r x u y‖^8 ≤ ‖weightedColumn (2*κ) r x u y‖^8 := by
    filter_upwards [torusMultiplication_coe (Spatial.Fourth.radial (2*κ') r x) u,
      torusMultiplication_coe (Spatial.Fourth.radial (2*κ) r x) u] with y hy hy'
    rw [weightedColumn,weightedColumn,hy,hy',norm_mul,norm_mul]
    simp only [Spatial.Fourth.radial,ContinuousMap.coe_mk,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hk])
        (div_nonneg dist_nonneg hr.le))) (norm_nonneg _)) _
  have hi := hm.mono' (f:=fun y => ‖weightedColumn (2*κ') r x u y‖^8)
    ((Lp.stronglyMeasurable _).norm.pow 8).aestronglyMeasurable (he.mono fun y hy => by
      rwa [Real.norm_of_nonneg (by positivity)])
  exact ⟨hi,(integral_mono_ae hi hm he).trans hc⟩

theorem JumpColumns.charges [NeZero n] (hz : h.JumpColumns n k z a κ r C G)
    (hj : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2) (ha : a.S = r^2)
    (hs : Real.sqrt (s.grid.t k) ≤ 2*r) (hε : h.data.i.ε * φ.radius ≤ r)
    (hk : 0 < κ) (hg : 0 ≤ w.2.1.2.1) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hp : columnAllowance q.setup (by positivity : 0 < κ/8) C G G ≤ G^3) :
    Nonempty (h.GradientCharges (coord n) k z a (show 0 < a.S/16 by linarith only [a.positive])
      (κ/8) r (w.2.1.2.1*G^3/r^6) (fun x u => beams n x (2*r) u) (4*r)) := by
  obtain ⟨⟨d,hd,hd',ht⟩,hE,hL,hcol⟩ := hz
  have hk' : 0 < κ/8 := by positivity
  have h₁ := h.package_ready hj hk' hr hε (mul_nonneg hg hG) hE hL
  have h₂ := dimension_fee q.setup hk' hr hu ha hG hg hC (pow_nonneg hG 3) hp
  have h₃ := h.heated_gradient (coord n) hj hr hu hd hd' hC hs ht hk'
    (mul_nonneg q.setup.nonneg (mul_nonneg hg hG))
    (fun x => (local_scale_eighth (hcol x) hr
      (show 4*(κ/8) ≤ 4*κ by linarith only [hk])).heat hj hr hs (by positivity)) h₁ h₂
  rw [show 4*r/2 = 2*r by ring] at h₃
  exact h₃

theorem jump_of_columns [NeZero n] {μ : Measure (ℕ → Ω)} (hμ : μ ≤ ν₀)
    (hz : ∀ᵐ z ∂μ, z ∈ h.safe k ∧ h.JumpColumns n k z a κ r C G)
    (hj : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2) (ha : a.S = r^2)
    (hs : Real.sqrt (s.grid.t k) ≤ 2*r) (hε : h.data.i.ε * φ.radius ≤ r)
    (hk : 0 < κ) (hg : 0 ≤ w.2.1.2.1) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hp : columnAllowance q.setup (by positivity : 0 < κ/8) C G G ≤ G^3) :
    ∀ᵐ z ∂μ, h.LocalJump n k z a (κ/8) r (Real.exp (4*(κ/8))*(w.2.1.2.1*G^3)) := by
  filter_upwards [hz,ae_mono hμ (h.local_jump n hj)] with z hz' h'
  obtain ⟨hc⟩ := hz'.2.charges hj hr hu ha hs hε hk hg hC hG hp
  exact h' hz'.1 a (by positivity : 0 < κ/8) hr ha
    (mul_nonneg hg (pow_nonneg hG 3)) hc

end Room
end Gauge
end Critical.Shield.Method.Vary
