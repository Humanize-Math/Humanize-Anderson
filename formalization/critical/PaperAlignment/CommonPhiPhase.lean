import PaperAlignment.CommonPhiChart
import PaperAlignment.CommonPhiCost
import PaperAlignment.CommonPhiJoint

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPhaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent Tangent.Cylindrical
open scoped ScoreNoise ContinuousMap
open Channel
local instance commonPhiPhaseRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiPhaseRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
set_option synthInstance.maxHeartbeats 150000

def sourceExponent (m : Method q.setup) := 2*PhiPlane.chargeExponent m + 52

private theorem energy_charge {K n R F : ℝ} (hR : 0 ≤ R) (hu : R ≤ Real.exp (K*n))
    (hf : F ≤ Real.exp (52*n)) : R^2*F ≤ Real.exp ((2*K+52)*n) := by
  refine (mul_le_mul_of_nonneg_left hf (sq_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR hu 2) (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  push_cast
  ring

namespace Interior
variable [StandardBorelSpace Ω] [Nonempty Ω]
  (h : Interior a L x) (hl : 1 < L) (hu : L < n+2)
  (hₐ : matrixCube Gₐ (1/8)) {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)
  {ρ : ℝ} {Γ I : Type} [MeasurableSpace Γ] (ν : Measure Γ)

/-- The remaining terminal estimate is evaluated on the prescribed
operators and one offset motion. Its input has no chart, transport
or energy certificate. -/
def RawTerminal (d : Channel.Stencil Γ I (j+1) n)
    (b : Raw.Readings ((h.phiPlane hl hu hₐ).channels j) Γ I n)
    (v : State) (hρ : 0 < ρ) (D : ℝ) : Prop :=
  let r := h.phiPlane hl hu hₐ
  let p := (h.allowed.phiView hₐ hj hs).onSource W
  let S := smoothing hₐ s hρ
  let V := r.jet j (direction x v) a.surface ∘ restore W
  let J := Region.compressed p.resolved (r.sheet hj).rate
  let H z := ‖S * (p.motion z v (V z) + J z ((b.motion W d).average ν z)) * S‖
  IntegrableOn H (restore W ⁻¹' r.safe j) P₀ ∧
    (∫ z in restore W ⁻¹' r.safe j, H z ∂P₀) ≤ Real.exp (2*s) * D

theorem raw_trial (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ n in atTop, ∀ {a : Gauge W φ m B n} {L s : ℝ} {x : State}
      (h : Interior a L x) (hl : 1 < L) (hu : L < n+2)
      {Gₐ : KineticMatrix} (hₐ : matrixCube Gₐ (1/8)) {j : ℕ}
      (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j),
    n ≤ L → 0 ≤ s → ∀ {Γ I : Type} [MeasurableSpace Γ] (ν : Measure Γ)
      [IsProbabilityMeasure ν] (d : Channel.Stencil Γ I (j+1) n)
      (b : Raw.Readings ((h.phiPlane hl hu hₐ).channels j) Γ I n)
      (v : State) {ρ : ℝ} (hρ : 0 < ρ) {D : ℝ},
    h.RawTerminal hl hu hₐ hj hs ν d b v hρ D →
    Nonempty (h.SourceTrial hl hu hₐ hj hs ν I (Directions (j+1)) v hρ (sourceExponent m) D) := by
  have ht : Tendsto (fun n : ℝ => Real.exp (-n)*φ.radius) atTop (𝓝 0) := by
    simpa only [zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const φ.radius
  filter_upwards [PhiPlane.charge_price (W:=W) (B:=B) φ m,
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),eventually_ge_atTop (1:ℝ)]
    with n he hc hn
  intro a L s x h hl hu Gₐ hₐ j hj hs hL h₀ Γ I _ ν _ d b v ρ hρ D hterm
  let r := h.phiPlane hl hu hₐ
  let p := (h.allowed.phiView hₐ hj hs).onSource W
  have ha : r.toPosition.data.i.ε * φ.radius < 1/2 := by
    rw [Position.data,record_scale,neg_neg]
    change Real.exp (-L)*φ.radius < 1/2
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hL)) φ.radius_nonneg).trans_lt hc
  have hv : p.bare.V = r.phase j ∘ restore W := by
    funext z
    unfold PhiPlane.phase PhiPlane.stage
    rw [r.toPosition.phiIdentify h.allowed (neg_neg _) rfl hₐ]
    rfl
  have hr : StronglyMeasurable p.resolved :=
    p.strong ((h.allowed.phiStrongPre hₐ j).comp_measurable (restore_measurable W))
  obtain ⟨⟨c⟩,hc⟩ := r.spin_charts (ν:=ν) d b p hj hn hv hr
  have hs' := he r ha j hj h₀
  have hh : 0 ≤ r.transportPrice j s := by unfold PhiPlane.transportPrice; positivity
  exact ⟨⟨r.transportPrice j s,b.motion W d,Region.compressed p.resolved (r.sheet hj).rate,
    c,energy_charge hh hs' hc,hterm⟩⟩

#print axioms raw_trial
end Interior
end Critical.Shield.Prescribed
