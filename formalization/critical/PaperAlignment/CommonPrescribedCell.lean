import PaperAlignment.CommonPrescribedEnvelope
import PaperAlignment.CommonPrescribedVelocity
import Critical.MeterLoss

/-! The excursion probability only has to be proved for simultaneous
failures of the two decisions in one physical cell. The clipping
condition is discharged on the original full law. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedCellFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 250000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P
local notation "Q₀" => normalProduct (Seed.product P)

open Tangent.Match Lifts
variable {Γ I U : Type} [MeasurableSpace Γ] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [CompleteSpace U] {ν : Measure Γ} [IsFiniteMeasure ν]
open RollingNoise.Six
open Method Alarm

theorem clip_allowance (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (K : ℝ) :
    ∀ᶠ B in atTop, OffBall.Clipping W φ (expense m K + 2) (B/2) := by
  have hp := expense_pos m K
  exact ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const
    (by norm_num : (0:ℝ) < 2)).eventually (OffBall.clipping W φ (by positivity))

namespace Interior
variable {h : Interior a L x} {hl : 1 < L} {hu : L < n+2}
  {hₐ : matrixCube Gₐ (1/8)} {j : ℕ} {hj : j ≤ a.grid.k} {hs : -s ∈ a.grid.arc j}
  {ρ E D : ℝ} {hρ : 0 < ρ}

structure TransportTrial (h : Interior a L x) (hl : 1 < L) (hu : L < n+2)
    (hₐ : matrixCube Gₐ (1/8)) (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)
    (ν : Measure Γ) (I U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    (v : State) (hρ : 0 < ρ) (K D : ℝ) where
  R : ℝ
  b : Tangent.Motion (Space Ω) Γ I U
  J : Space Ω → U →L[ℝ] Operator
  transport : (h.allowed.view hₐ hj hs).Transport (Method.supply P) b ν J R
  energy : R^2 * (ν.real univ *
      ∫ u, ‖b.raw u.2 u.1‖^2 ∂(Method.supply P).prod ν) ≤ Real.exp (K*n)
  final :
    let S := smoothing hₐ s hρ
    let r := h.plane hl hu hₐ
    let V := r.jet j (direction x v) a.surface
    let H z := ‖S * ((h.allowed.view hₐ hj hs).motion z v (V z) + J z (b.average ν z)) * S‖
    IntegrableOn H (r.safe j) (Method.supply P) ∧ (∫ z in r.safe j, H z ∂(Method.supply P)) ≤
      Real.exp (2*s) * D

theorem cell_trial (K E : ℝ) (d : ℕ) (hc : OffBall.Clipping W φ (expense m K+2) (B/2)) :
    ∀ᶠ n in atTop, ∀ {s : ℝ}, 0 ≤ s → s ≤ n/100 →
    ∀ {a : Gauge W φ m B n} {L : ℝ} {x v : State} (h : Interior a L x)
      (hl : 1 < L) (hu : L < n+2) {Gₐ : KineticMatrix}
      (hₐ : matrixCube Gₐ (1/8)) {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)
      {ρ : ℝ} (hρ : 0 < ρ) {D : ℝ},
    n ≤ L → speed x v ≤ Real.exp (4*n) → (h.plane hl hu hₐ).Exclusion j (expense m K) →
    h.TransportTrial hl hu hₐ hj hs ν I U v hρ K D →
    Nonempty (h.Trial hl hu hₐ hj hs ν I U v hρ E D ((n^d)⁻¹)) := by
  obtain ⟨T,ht⟩ := hc
  filter_upwards [uniform_price (W := W) (φ := φ) (B := B) m E K d,
    eventually_ge_atTop T,eventually_ge_atTop |q.setup.loss.K|] with n he hn hk
  intro s hs₀ hs' a L x v h hl hu Gₐ hₐ j hj hs ρ hρ D hL hv hF b
  let r := h.plane hl hu hₐ
  let p := r.toPosition.data
  have hp := expense_pos m K
  have ht' : n ≤ p.i.length := by
    change n ≤ (record r.toPosition.pos _).i.length
    rw [record_length]
    simpa only [input,neg_neg] using hL
  have hclip := ht p.i (hn.trans ht') p.size.strength
  have hsafe : (Method.supply P).real (r.safe j)ᶜ ≤ Real.exp (-(expense m K+2)*n) := by
    refine r.safe_price hj hk (hclip.trans (Real.exp_le_exp.mpr ?_)) hF
    rw [show expense m K+2+1 = expense m K+3 by ring]
    exact mul_le_mul_of_nonpos_left ht' (by linarith only [hp])
  refine ⟨⟨b.R,b.b,b.J,b.transport,a.surface,a.surface_coupled,b.final,?_⟩⟩
  intro u
  have hi : 0 ≤ ∫ z, ‖b.b.raw z.2 z.1‖^2 ∂(Method.supply P).prod ν :=
    integral_nonneg fun _ => sq_nonneg _
  have hw : 0 ≤ u := by unfold u; positivity
  have hbound := he hs₀ hs' hw b.energy (a := a) hv
  refine (mul_le_mul_of_nonneg_left hbound (measureReal_nonneg)).trans
    ((mul_le_mul_of_nonneg_right hsafe (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [a.pos]

#print axioms cell_trial
end Interior
end Critical.Shield.Prescribed
