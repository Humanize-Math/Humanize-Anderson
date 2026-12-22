import PaperAlignment.CommonPhiPriorStopped
import PaperAlignment.CommonPhiJoint
import PaperAlignment.CommonPhiVaryIncrement
import PaperAlignment.CommonPhiVaryAll
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPriorAverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable [StandardBorelSpace Ω]
def Before (h : Interior a L x) (hl : 1 < L) (hu : L < n+2)
    (hₐ : matrixCube Gₐ (1/8)) (j : ℕ) (D : ℝ) :=
  let r := h.phiPlane hl hu hₐ
  |q.setup.loss.K| ≤ n → (Method.supply P).real r.clip ≤ Real.exp (-(D+3)*n) → r.FirstBound j D

theorem prior_average {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (K : ℝ) (d : ℕ)
    (hc : OffBall.Clipping W φ (expense m K+2) (B/2)) :
    ∀ᶠ n in atTop, ∀ {Γ I U : Type} [MeasurableSpace Γ] [NormedAddCommGroup U]
      [NormedSpace ℝ U] [CompleteSpace U] {ν : Measure Γ} [IsFiniteMeasure ν] {s : ℝ}, 0 ≤ s → s ≤ n/100 →
    ∀ {a : Gauge W φ m B n} {L : ℝ} {x v : State} (h : Interior a L x)
      (hl : 1 < L) (hu : L < n+2) {Gₐ : KineticMatrix}
      (hₐ : matrixCube Gₐ (1/8)) {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)
      {ρ : ℝ} (hρ : 0 < ρ) {D : ℝ},
    n ≤ L → speed x v ≤ Real.exp (4*n) → h.Before hl hu hₐ j (expense m K) →
    h.SourceTrial hl hu hₐ hj hs ν I U v hρ K D →
    ρ < 1/32 → D ≤ C * Real.exp (-(1-1/100)/4*n) →
    ∀ {θ l : ℕ → ℝ} {y : ℕ → State} {H : ℕ → KineticMatrix} {hH : ∀ i, matrixCube (H i) (1/8)}
      (u : ∀ i, PhiPlane a (hH i) (ray (l i) (y i) v (θ i)))
      (w : ∀ i, PhiPlane a (hH i) (input (l i) (y i))),
    Tendsto l atTop (𝓝 L) → Tendsto y atTop (𝓝 x) → Tendsto θ atTop (𝓝[≠] (0:ℝ)) →
    PhiPlane.Approaching H Gₐ →
    ∀ f : UnitTorusL2, ‖f‖ ≤ E →
    ∀ᶠ i in atTop, dist (((u i).exposure hj hs).average Q₀ ((n^d)⁻¹) f)
      (((w i).exposure hj hs).average Q₀ ((n^d)⁻¹) f) / |θ i| ≤ 3 * Real.exp (-n/10) := by
  obtain ⟨T,ht⟩ := hc
  filter_upwards [uniform_price (W := W) (φ := φ) (B := B) m E K d,
    Gauge.account W φ m B,eventually_ge_atTop T,eventually_ge_atTop |q.setup.loss.K|,
    Exposure.moving_test_all (P:=Q₀) hC hE d] with n he ha hn hk hmain
  intro Γ I U _ _ _ _ ν _ s hs₀ hs' a L x v h hl hu Gₐ hₐ j hj hs ρ hρ D hL hv hF b
    hr hD θ l y H hH u w hl' hy hθ hm
  let r := h.phiPlane hl hu hₐ
  let p := r.toPosition.data
  have hp := expense_pos m K
  have ht' : n ≤ p.i.length := by
    change n ≤ (record r.toPosition.pos _).i.length
    rw [record_length]
    simpa only [input,neg_neg] using hL
  have hclip := ht p.i (hn.trans ht') p.size.strength
  have hsafe : (Method.supply P).real (r.safe j)ᶜ ≤ Real.exp (-(expense m K+2)*n) := by
    have hclip' : (Method.supply P).real r.clip ≤ Real.exp (-(expense m K+3)*n) := by
      refine hclip.trans (Real.exp_le_exp.mpr ?_)
      rw [show expense m K+2+1 = expense m K+3 by ring]
      exact mul_le_mul_of_nonpos_left ht' (by linarith only [hp])
    exact r.first_price hj hk hclip' (hF hk hclip')
  let Y := (h.allowed.phiView hₐ hj hs).onSource W
  let V := r.jet j (direction x v) a.surface ∘ restore W
  have hc := PhiPlane.moving_ray hl' hy hθ h.coupling v
  have ht := r.toPosition.phiIdentify h.allowed (neg_neg _) rfl hₐ
  have hv' : Y.bare.V = r.phase j ∘ restore W := by
    funext z
    unfold PhiPlane.phase PhiPlane.stage
    rw [ht]
    rfl
  have hu' : Y.bare.ref = (r.stage j).ref := by
    unfold PhiPlane.stage
    rw [ht]
    rfl
  have hh : StronglyMeasurable Y.resolved :=
    Y.strong ((h.allowed.phiStrongPre hₐ j).comp_measurable (restore_measurable W))
  refine hmain (B:=q.setup.potential/a.startTime) (ν:=ν) (s:=s) (by linarith only [hs']) hρ hr (v:=v) Y hH
    (fun i => (u i).exposure hj hs) (fun i => (w i).exposure hj hs) θ b.b b.J V
    (Y:=physicalCharge m n x v) (K:=expense m K) hm ?_ ?_ ?_ hh b.transport
    b.final.1 b.final.2 hD ((r.safe_meas hj).preimage (restore_measurable W)) ?_ ?_
    (by unfold physicalCharge; positivity) ?_ ?_
  · rw [hu']
    exact r.bare_principal_chord u w hc j
  · intro i
    exact PhiPlane.moving_affine u w i j
  · intro i z
    exact (w i).allowed.phiBounded (hH i) hj (restore W z)
  · rw [hv']
    exact r.moving_restored_chord hm u w hc hj
  · exact PhiPlane.moving_increments hj r u w (ha a) hc
      (PhiPlane.moving_distance hy hθ h.coupling v l)
  · have hi : 0 ≤ ∫ z, ‖b.b.raw z.2 z.1‖^2 ∂(μ).prod ν :=
      integral_nonneg fun _ => sq_nonneg _
    exact he hs₀ hs' (by positivity) b.energy (a:=a) hv
  · rw [← r.phiRestoredRisk hj] at hsafe
    exact hsafe.trans (Real.exp_le_exp.mpr (by linarith only [a.pos]))

end Interior
end Critical.Shield.Prescribed
