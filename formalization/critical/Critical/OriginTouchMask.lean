import Critical.OriginTouchActual

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchMaskInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchMaskTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f : H}



open scoped ComplexConjugate
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

local notation "ν₁" => Seed.product P

theorem short_more {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {A}, N ≤ A → Scale (root N) (-400) (Real.exp (-b*A)) := by
  filter_upwards [short_exp (half_pos hb)] with N h
  intro A ha
  have hh := (h ha).sq
  rw [sq,← Real.exp_add,show -(b/2)*A + -(b/2)*A = -b*A by ring] at hh
  exact hh

end Shot
namespace Room
open Shot
local notation "ν₁" => Seed.product P

theorem jetBill_tight (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ →
    ∀ j < s.grid.k, let σ := Tangent.Radii.radius N A θ 0
    s.grid.t j ≤ σ^2 → σ ≤ 1 → h.Activation j (Real.exp (-b*A)) →
    Paid (ν₁) (h.jetBill ψ σ j) (root N^(-300:ℤ)) := by
  obtain ⟨D,hD,ht⟩ := jet_tail W φ ψ m B J
  filter_upwards [ht,short_more (b:=3) (by norm_num),short_more (half_pos hb),
    grows.eventually (eventually_ge_atTop D),grows.eventually (eventually_ge_atTop (2:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    bill_ceiling W φ m B,bill_exp W φ m B hb] with N h₁ h₂ h₃ hd hx he hs ha
  intro A θ s w h hw p j hj σ ht hσ hu
  have hc := h.jetBill_price ψ σ j hσ (p.pos (Nat.zero_le _)) hD
    (hs h p j hj ht) (ha h p j hj ht hu) (h₁ h hw p)
  have he' : Scale (root N) 3 (σ^2/h.data.i.ε^2) := by
    refine ⟨hx,by positivity,?_⟩
    refine (h.shot_ratio hw p).trans ((mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq ?_)
    rw [show (3:ℤ) = ((3:ℕ):ℤ) by rfl,zpow_natCast]
    ring
  exact hc.raise ((((Scale.fixed hx hD.le hd).mul he').mul (h₃ p.low)).add (h₂ p.low)
    (l:=-300) (by decide) (by decide)).le


end Room
namespace Shot
open RollingNoise.Six
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y
local notation "ν₁" => Seed.product P

theorem velocity_price (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input)
    (hj : s.grid.firstFace y < s.grid.k) (hs : 0 < σ) (hu : σ ≤ 1) (hπ : 2*Real.pi*σ ≤ 1)
    (ht : (c₀).S = σ^2) {F : (ℕ → Ω) → ℝ} (hf : Paid (ν₁) F R)
    (hv : ∀ᵐ z ∂ν₀, z ∈ h.safe (k₀) →
      h.totalBill σ (k₀) z * (σ^2*h.weightAt v z) ≤ F z) :
    Paid (ν₁) (fun z => σ^2*p.velocityMode h v z) R := by
  refine hf.mono ?_
  filter_upwards [h.one_mask hw v hj p.arc hs hu hπ ht,hv] with z hz hq
  by_cases hS : z ∈ h.safe (k₀)
  · rw [velocityMode,indicator_of_mem hS,abs_mul,abs_of_nonneg (sq_nonneg _)]
    have hi : ‖p.insertionAt h v 0 z‖ ≤ _ := hz (h.safe_good hS)
    refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hi)
      (sq_nonneg σ)).trans ?_
    rw [mul_left_comm]
    exact (hq hS).trans (le_abs_self _)
  rw [velocityMode,indicator_of_not_mem hS,mul_zero,abs_zero]
  exact abs_nonneg _

theorem velocity_trio (d : JetSplit φ) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hj : s.grid.firstFace y < s.grid.k) (hi : Real.exp (-(A+2)) < h.data.i.ε)
    (hs : 0 < σ) (hu : σ ≤ 1) (hπ : 2*Real.pi*σ ≤ 1)
    (ht : (c₀).S = σ^2) (h₁ : Paid (ν₁) (h.jetBill d.up σ (k₀)) R)
    (h₂ : Paid (ν₁) (h.jetBill d.down σ (k₀)) R)
    (h₃ : (∫ z, h.totalBill σ (k₀) z ∂ν₀) ≤ L) :
    let Z := fun v M => Paid (ν₁) (fun z => σ^2*p.velocityMode h v z) M
    Z lengthMove (d.a*R+d.b*R) ∧ Z (scalarMove σ) L ∧
      Z (noiseMove w) (B*(σ^2/h.data.i.ε^2)*L) := by
  intro Z
  have hc : Paid (ν₁) (h.totalBill σ (k₀)) L :=
    ⟨_,h.totalBill_int σ _,h₃,.of_forall fun z => (abs_of_nonneg (h.totalBill_nn σ _ z)).le⟩
  have hB := (s.start 0).hb
  refine ⟨p.velocity_price h hw _ hj hs hu hπ ht
    ((h₁.mul d.positive.le).add (h₂.mul d.positive'.le)) ?_,
    p.velocity_price h hw _ hj hs hu hπ ht hc ?_,
    p.velocity_price h hw _ hj hs hu hπ ht
      (hc.mul (by positivity : 0 ≤ B*(σ^2/h.data.i.ε^2))) ?_⟩
  · exact (h.derivative_charge d hi _ _).mono (fun _ hz _ => hz)
  · filter_upwards with z _
    exact mul_le_of_le_one_right (h.totalBill_nn _ _ z)
      ((mul_le_mul_of_nonneg_left (scalar_weight h σ z) (sq_nonneg _)).trans_eq (by field_simp))
  filter_upwards with z hz
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.noise_weight z (h.safe_good hz).1)
    (sq_nonneg σ)) (h.totalBill_nn _ _ z)).trans_eq (by ring)
end Shot
end Gauge
end Critical.Shield.Method.Vary
