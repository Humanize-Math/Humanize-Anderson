import PaperAlignment.FixedResponse
import PaperAlignment.FixedAt
import Critical.MeterPhysicalConvex

/-! Convexity at every fixed reference. Use the original operator-valued
tangent, evaluated on the reference-dependent incident vectors. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot (-N/100)) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}


open Tangent Lens
local notation "E₀" => h.safe (g.grid.firstFace (-N/100))
variable {v : Input} {a d ε : ℝ} (hw : ∀ᶠ u in 𝓝 w, g.Room u)

include hw in
theorem ref_affine (u v : Input) (a d : ℝ) (k : Grid 4) :
    ∀ᵐ z ∂(ν₀).restrict (E₀),
      p.testActual h hx₀ (a • u + d • v) k z =
        a*p.testActual h hx₀ u k z + d*p.testActual h hx₀ v k z := by
  filter_upwards [p.tangentMap_eq h hw (a • u + d • v),p.tangentMap_eq h hw u,
    p.tangentMap_eq h hw v] with z h₀ h₁ h₂
  rw [testActual,testActual,testActual,p.ref_response,p.ref_response,p.ref_response,
    ← h₀,← h₁,← h₂,map_add,map_smul,map_smul]
  let f := Pin.heat (c₀) (p.refInput h hx₀ z k)
  let r := (refSum t₀ (kinetic x₀) k)^2*(c₀).base^2
  let R := Rebase.probe f
  have hid (T : Operator) : (⟪T f,f⟫_ℂ).re = R T := by
    rw [← inner_conj_symm,Complex.conj_re]
    rfl
  rw [hid,hid,hid]
  change r * R (a • p.tangentMap h z u + d • p.tangentMap h z v) =
    a*(r*R (p.tangentMap h z u))+d*(r*R (p.tangentMap h z v))
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

variable (hmatrix : ∀ᶠ z in 𝓝 w, Allows β z x₀)

include hw hmatrix b in
theorem ref_convex_scalar (ha : N ≤ A)
    (hu : ‖u‖ ≤ Real.exp (8*A)) (hv : ‖v‖ ≤ Real.exp (8*A))
    (h₁ : 0 ≤ a) (h₂ : 0 ≤ d) (he : a+d = 1)
    (hk : lowProbe k) (hm : Measurable F) (hf : ∀ z, |F z| ≤ X^8)
    (hU : |∫ z in (E₀), F z*p.testActual h hx₀ u k z ∂ν₀| ≤ ε)
    (hV : |∫ z in (E₀), F z*p.testActual h hx₀ v k z ∂ν₀| ≤ ε) :
    |∫ z in (E₀), F z*p.testActual h hx₀ (a • u+d • v) k z ∂ν₀| ≤ ε := by
  have hi := (p.fixed_screen_square h b hx₀ hmatrix ha hw hu hk hm hf).1
  have hj := (p.fixed_screen_square h b hx₀ hmatrix ha hw hv hk hm hf).1
  have hh : ∀ᵐ z ∂(ν₀).restrict (E₀), F z*p.testActual h hx₀ (a • u+d • v) k z =
      a*(F z*p.testActual h hx₀ u k z)+d*(F z*p.testActual h hx₀ v k z) := by
    filter_upwards [p.ref_affine h hx₀ hw u v a d k] with z hz
    rw [hz]; ring
  rw [integral_congr_ae hh,integral_add (hi.const_mul a) (hj.const_mul d),
    integral_const_mul,integral_const_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg h₂]
  exact (add_le_add (mul_le_mul_of_nonneg_left hU h₁)
    (mul_le_mul_of_nonneg_left hV h₂)).trans_eq (by rw [←add_mul,he,one_mul])

include hw hmatrix b in
theorem ref_convex (ha : N ≤ A)
    (hu : ‖u‖ ≤ Real.exp (8*A)) (hv : ‖v‖ ≤ Real.exp (8*A))
    (h₁ : 0 ≤ a) (h₂ : 0 ≤ d) (he : a+d = 1)
    (hU : p.AtReference h hx₀ u ε) (hV : p.AtReference h hx₀ v ε) :
    p.AtReference h hx₀ (a • u+d • v) ε := by
  constructor
  · intro l hl
    have hh := p.ref_convex_scalar h b hx₀ hw hmatrix ha hu hv h₁ h₂ he hl
      (ε:=ε) (F:=fun _ => 1) measurable_const (fun _ => by rw [abs_one]; exact one_le_pow₀ b.account.one)
    simp only [one_mul] at hh
    exact hh (hU.field l hl) (hV.field l hl)
  exact p.ref_convex_scalar h b hx₀ hw hmatrix ha hu hv h₁ h₂ he (k:=0) (Or.inl rfl)
    (p.fixed_screen_centered_meas h hx₀) (p.fixed_screen_centered_bound h b hx₀ ha)
    hU.mixed hV.mixed


end Shot
end Gauge
end Critical.Shield.Method.Vary
