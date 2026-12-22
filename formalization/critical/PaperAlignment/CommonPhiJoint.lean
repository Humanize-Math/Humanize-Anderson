import PaperAlignment.CommonPhiFlexible
import PaperAlignment.CommonPhiReplay
import PaperAlignment.CommonPhiRaw
import PaperAlignment.CommonPhiReturn

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiJointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "μ" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => Seed.product P

open Tangent.Match Lifts
variable {Γ I U : Type} [MeasurableSpace Γ] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [CompleteSpace U] {ν : Measure Γ} [IsFiniteMeasure ν]
open RollingNoise.Six
open Method Alarm
namespace Interior
variable {h : Interior a L x} {hl : 1 < L} {hu : L < n+2}
  {hₐ : matrixCube Gₐ (1/8)} {j : ℕ} {hj : j ≤ a.grid.k} {hs : -s ∈ a.grid.arc j}
  {ρ E D : ℝ} {hρ : 0 < ρ}

structure SourceTrial (h : Interior a L x) (hl : 1 < L) (hu : L < n+2)
    (hₐ : matrixCube Gₐ (1/8)) (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)
    (ν : Measure Γ) (I U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    (v : State) (hρ : 0 < ρ) (K D : ℝ) where
  R : ℝ
  b : Tangent.Motion (ℕ → Ω) Γ I U
  J : (ℕ → Ω) → U →L[ℝ] Operator
  transport : ((h.allowed.phiView hₐ hj hs).onSource W).Transport (μ) b ν J R
  energy : R^2 * (ν.real univ *
      ∫ u, ‖b.raw u.2 u.1‖^2 ∂(μ).prod ν) ≤ Real.exp (K*n)
  final :
    let S := smoothing hₐ s hρ
    let r := h.phiPlane hl hu hₐ
    let V := r.jet j (direction x v) a.surface ∘ restore W
    let H z := ‖S * (((h.allowed.phiView hₐ hj hs).onSource W).motion z v (V z) + J z (b.average ν z)) * S‖
    IntegrableOn H (restore W ⁻¹' r.safe j) (μ) ∧ (∫ z in restore W ⁻¹' r.safe j, H z ∂(μ)) ≤
      Real.exp (2*s) * D

variable [StandardBorelSpace Ω]
theorem phiSourceTrial (K E : ℝ) (d : ℕ) (hc : OffBall.Clipping W φ (expense m K+2) (B/2)) :
    ∀ᶠ n in atTop, ∀ {Γ I U : Type} [MeasurableSpace Γ] [NormedAddCommGroup U]
      [NormedSpace ℝ U] [CompleteSpace U] {ν : Measure Γ} [IsFiniteMeasure ν] {s : ℝ}, 0 ≤ s → s ≤ n/100 →
    ∀ {a : Gauge W φ m B n} {L : ℝ} {x v : State} (h : Interior a L x)
      (hl : 1 < L) (hu : L < n+2) {Gₐ : KineticMatrix}
      (hₐ : matrixCube Gₐ (1/8)) {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)
      {ρ : ℝ} (hρ : 0 < ρ) {D : ℝ},
    n ≤ L → speed x v ≤ Real.exp (4*n) → (h.phiPlane hl hu hₐ).Exclusion j (expense m K) →
    h.SourceTrial hl hu hₐ hj hs ν I U v hρ K D →
    Nonempty (Exposure.BatchTrial Q₀ (fun t => (h.phiPath hₐ hj hs v t).onSource W) ν I U v hρ
      (q.setup.potential/a.startTime) E n D ((n^d)⁻¹)) := by
  obtain ⟨T,ht⟩ := hc
  filter_upwards [uniform_price (W := W) (φ := φ) (B := B) m E K d,
    Gauge.account W φ m B,
    eventually_ge_atTop T,eventually_ge_atTop |q.setup.loss.K|] with n he ha hn hk
  intro Γ I U _ _ _ _ ν _ s hs₀ hs' a L x v h hl hu Gₐ hₐ j hj hs ρ hρ D hL hv hF b
  let r := h.phiPlane hl hu hₐ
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
  suffices hh : Nonempty (Exposure.RegularTrial Q₀ (fun t => (h.phiPath hₐ hj hs v t).onSource W) ν I U v hρ
      (q.setup.potential/a.startTime) E n D ((n^d)⁻¹) (physicalCharge m n x v)) by
    obtain ⟨l⟩ := hh
    exact ⟨l.batch a.pos (by unfold physicalCharge; positivity) (h.phiRestoredIncrements v hl hu hₐ hj hs (ha a))⟩
  refine ⟨⟨b.R,b.b,b.J,?_,restore W ⁻¹' r.safe j,(r.safe_meas hj).preimage (restore_measurable W),
    r.jet j (direction x v) a.surface ∘ restore W,?_,?_,?_⟩⟩
  · rw [h.phiPathZero]
    exact b.transport
  · intro u ht
    filter_upwards [ae_restrict_of_ae (h.phiRestoredDifferential v hl hu hₐ hj hs a.surface_coupled ht),
      ae_restrict_mem ((r.safe_meas hj).preimage (restore_measurable W))] with z hz hg
    exact hz (r.safe_good hg)
  · rw [h.phiPathZero]
    exact b.final
  intro u
  have hi : 0 ≤ ∫ z, ‖b.b.raw z.2 z.1‖^2 ∂(μ).prod ν :=
    integral_nonneg fun _ => sq_nonneg _
  have hw : 0 ≤ u := by unfold u; positivity
  have hbound := he hs₀ hs' hw b.energy (a := a) hv
  rw [← r.phiRestoredRisk hj] at hsafe
  refine (mul_le_mul_of_nonneg_left hbound (measureReal_nonneg)).trans
    ((mul_le_mul_of_nonneg_right hsafe (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [a.pos]

#print axioms phiSourceTrial
end Interior

end Critical.Shield.Prescribed
