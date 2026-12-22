import PaperAlignment.CommonPhiDirection
import PaperAlignment.CommonPhiIncrement
import PaperAlignment.CommonPhiDynamic
import PaperAlignment.CommonPrescribedCell
import PaperAlignment.CommonPrescribedSite

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiTrialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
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
namespace Interior
variable {h : Interior a L x} {hl : 1 < L} {hu : L < n+2}
  {hₐ : matrixCube Gₐ (1/8)} {j : ℕ} {hj : j ≤ a.grid.k} {hs : -s ∈ a.grid.arc j}
  {ρ E D : ℝ} {hρ : 0 < ρ}

structure PhiTransportTrial (h : Interior a L x) (hl : 1 < L) (hu : L < n+2)
    (hₐ : matrixCube Gₐ (1/8)) (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)
    (ν : Measure Γ) (I U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    (v : State) (hρ : 0 < ρ) (K D : ℝ) where
  R : ℝ
  b : Tangent.Motion (Space Ω) Γ I U
  J : Space Ω → U →L[ℝ] Operator
  transport : (h.allowed.phiView hₐ hj hs).Transport (Method.supply P) b ν J R
  energy : R^2 * (ν.real univ *
      ∫ u, ‖b.raw u.2 u.1‖^2 ∂(Method.supply P).prod ν) ≤ Real.exp (K*n)
  final :
    let S := smoothing hₐ s hρ
    let r := h.phiPlane hl hu hₐ
    let V := r.jet j (direction x v) a.surface
    let H z := ‖S * ((h.allowed.phiView hₐ hj hs).motion z v (V z) + J z (b.average ν z)) * S‖
    IntegrableOn H (r.safe j) (Method.supply P) ∧ (∫ z in r.safe j, H z ∂(Method.supply P)) ≤
      Real.exp (2*s) * D

theorem phiCellTrial (K E : ℝ) (d : ℕ) (hc : OffBall.Clipping W φ (expense m K+2) (B/2)) :
    ∀ᶠ n in atTop, ∀ {s : ℝ}, 0 ≤ s → s ≤ n/100 →
    ∀ {a : Gauge W φ m B n} {L : ℝ} {x v : State} (h : Interior a L x)
      (hl : 1 < L) (hu : L < n+2) {Gₐ : KineticMatrix}
      (hₐ : matrixCube Gₐ (1/8)) {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)
      {ρ : ℝ} (hρ : 0 < ρ) {D : ℝ},
    n ≤ L → speed x v ≤ Real.exp (4*n) → (h.phiPlane hl hu hₐ).Exclusion j (expense m K) →
    h.PhiTransportTrial hl hu hₐ hj hs ν I U v hρ K D →
    Nonempty (Exposure.BatchTrial Q₀ (h.phiPath hₐ hj hs v) ν I U v hρ
      (q.setup.potential/a.startTime) E n D ((n^d)⁻¹)) := by
  obtain ⟨T,ht⟩ := hc
  filter_upwards [uniform_price (W := W) (φ := φ) (B := B) m E K d,
    Gauge.account W φ m B,
    eventually_ge_atTop T,eventually_ge_atTop |q.setup.loss.K|] with n he ha hn hk
  intro s hs₀ hs' a L x v h hl hu Gₐ hₐ j hj hs ρ hρ D hL hv hF b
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
  suffices hh : Nonempty (Exposure.RegularTrial Q₀ (h.phiPath hₐ hj hs v) ν I U v hρ
      (q.setup.potential/a.startTime) E n D ((n^d)⁻¹) (physicalCharge m n x v)) by
    obtain ⟨l⟩ := hh
    exact ⟨l.batch a.pos (by unfold physicalCharge; positivity) (h.phiIncrements v hl hu hₐ hj hs (ha a))⟩
  refine ⟨⟨b.R,b.b,b.J,?_,r.safe j,r.safe_meas hj,r.jet j (direction x v) a.surface,?_,?_,?_⟩⟩
  · rw [h.phiPathZero]
    exact b.transport
  · intro u ht
    filter_upwards [ae_restrict_of_ae (h.phiDifferential v hl hu hₐ hj hs a.surface_coupled ht),
      ae_restrict_mem (r.safe_meas hj)] with z hz hg
    exact hz (r.safe_good hg)
  · rw [h.phiPathZero]
    exact b.final
  intro u
  have hi : 0 ≤ ∫ z, ‖b.b.raw z.2 z.1‖^2 ∂(Method.supply P).prod ν :=
    integral_nonneg fun _ => sq_nonneg _
  have hw : 0 ≤ u := by unfold u; positivity
  have hbound := he hs₀ hs' hw b.energy (a := a) hv
  refine (mul_le_mul_of_nonneg_left hbound (measureReal_nonneg)).trans
    ((mul_le_mul_of_nonneg_right hsafe (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [a.pos]

#print axioms phiCellTrial
end Interior

theorem phiAnchorTest {C E :ℝ} (hC:0≤C) (hE:0≤E) (K:ℝ) (d:ℕ) :
    ∀ᶠ B in atTop, ∀ᶠ n in atTop, ∀ {a : Gauge W φ m B n} {i : Cutoff} {x : State}
      {Gₐ:KineticMatrix} (p : AnchorSite a i x Gₐ) {ρ θ : ℝ} (hρ:0<ρ), ρ<1/32 →
    ∀ {T : Readings MatrixData},
    Chain T C (coefficient Gₐ) n θ x.2.1 →
    (p.interior.phiPlane p.lower p.upper p.matrix).Exclusion (terminalFace a) (expense m K) →
    (∀ X, Ends T C (coefficient Gₐ) n θ x.2.1 X →
      Nonempty (p.interior.PhiTransportTrial p.lower p.upper p.matrix p.index p.arc ν I U
        (velocity n θ X) hρ K (T.D (Tangent.Radii.count n n θ) X))) →
    ∃ X, Ends T C (coefficient Gₐ) n θ x.2.1 X ∧ ∀ f : UnitTorusL2, ‖f‖ ≤ E →
      let b := p.interior.phiPath p.matrix p.index p.arc (velocity n θ X)
      Filter.limsup (fun t => dist ((b t).average Q₀ ((n^d)⁻¹) f)
        ((b 0).average Q₀ ((n^d)⁻¹) f) / |t|) (𝓝[≠] 0) ≤ 2 * Real.exp (-n/10) := by
  filter_upwards [clip_allowance W φ m K] with B hb
  filter_upwards [phiAnchorDirection (W:=W) (φ:=φ) (m:=m) (B:=B) (ν:=ν) (I:=I)
      (U:=U) hC hE d, Interior.phiCellTrial (ν:=ν) (I:=I) (U:=U) K E d hb,
    eventually_ge_atTop (8:ℝ), eventually_ge_atTop (Tangent.cost C + C),
    eventually_ge_atTop (184*(1+C))] with n he hu hn hk hm
  intro a i x Gₐ p ρ θ hρ hr T c hF b
  refine he (s:=n/100) (by linarith) p.interior p.index p.arc p.matrix hρ hr c ?_
  intro X hx
  obtain ⟨t⟩ := b X hx
  exact hu (s:=n/100) (by linarith only [hn]) le_rfl p.interior p.lower p.upper p.matrix
    p.index p.arc hρ p.length (velocity_bound c hx hn hk hm) hF t

#print axioms phiAnchorTest
end Critical.Shield.Prescribed
