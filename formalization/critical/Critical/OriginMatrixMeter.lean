import Critical.OriginNoiseMeter
import Critical.OriginMatrixField
import Critical.OriginMatrixCosts

/-! Separate the moving mask contribution without replacing it by a
deterministic operator norm on all of the microscopic cells. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originMatrixMeterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (p : s.Shot y) (h : s.Room w)
local notation "k₀" => s.grid.firstFace y
local notation "c₀" => h.contact p.bound p.arc
open Outer.Modulation
local notation "H" => UnitTorusL2
local notation "ν₁" => Seed.product P

def kineticMove (u : MatrixData) : Input :=
  (0,(0,0,u),0)

theorem matrix_forward (σ g : ℝ) (u : MatrixData) :
    forward σ g (0,0,0,u) = kineticMove u := by
  simp [forward,kineticMove]

theorem matrix_initial (u : MatrixData) (z : ℕ → Ω) :
    h.initialJet (kineticMove u) s.surface z = 0 := by
  simp [Room.initialJet,Room.rawJet,kineticMove]

theorem reserve_nn (s : Gauge W φ m B A) : 0 ≤ s.reserve := by
  have := s.startTime_pos
  have := q.setup.bound
  unfold reserve
  positivity

theorem matrix_weight (u : MatrixData) (z : ℕ → Ω) :
    h.weightAt (kineticMove u) z = ‖u‖*s.reserve := by
  rw [Room.weightAt,matrix_initial,norm_zero,max_eq_left (mul_nonneg (norm_nonneg _) (reserve_nn s))]
  rfl

theorem matrix_test (u : MatrixData) (k : I) (z : ℕ → Ω) :
    p.responseAt h (kineticMove u) k z - principalAt (kineticMove u).2.1 k =
      (matrixError (c₀) (kineticMove u).2.1 k z).re -
        (p.insertionAt h (kineticMove u) k z).re := by
  let v := kineticMove u
  rw [response_test,initial_split,matrix_initial,zero_add]
  have hh := matrix_response (c₀) z v.2.1 k
  rw [testingAt,ContinuousLinearMap.zero_apply,add_zero] at hh
  rw [testingAt,inner_add_left,Complex.add_re]
  unfold insertionAt
  change _ - principalAt v.2.1 k =
    (matrixError (c₀) v.2.1 k z).re - _
  unfold v at *
  linarith only [hh]

theorem matrix_bound (hw : ∀ᶠ u in 𝓝 w, s.Room u) {σ : ℝ}
    (hj : s.grid.firstFace y < s.grid.k) (hr : 0 ≤ R) (ha : h.Activation (k₀) R)
    (hi : h.data.i.ε * φ.radius < 1 / 2)
    (hs : 0 < σ) (hu : σ ≤ 1) (hπ : 2*Real.pi*σ ≤ 1) (ht : (c₀).S = σ^2)
    (u : MatrixData) (k : I) (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    let F := p.spectrum h hw σ (0,0,0,u) - (ν₀).real (h.safe (k₀)) • bowl (tensor u)
    let L := h.liftCost (k₀) R (σ^2)
    let D := h.fieldCost (k₀) R (σ^2)
    |2*F 0-F k-F (-k)| ≤ (4096*L+1600000*σ^2*D*L)*‖u‖ +
      (∫ z, h.totalBill σ (k₀) z ∂ν₀) * (σ^2*(‖u‖*s.reserve)) := by
  intro F L D
  let v := kineticMove u
  let G := fun k z => p.responseAt h v k z - principalAt v.2.1 k
  let μ := (ν₀).restrict (h.safe (k₀))
  have hg (l) : Integrable (G l) μ :=
    (p.response_int h hw v l).sub (integrable_const _)
  have hf (l) : F l = ∫ z, G l z ∂μ := by
    unfold F G μ
    rw [Pi.sub_apply,Pi.smul_apply,p.spectrum_expansion,matrix_forward,
      integral_sub (p.response_int h hw v l) (integrable_const _),setIntegral_const]
    rfl
  have h₀ : Integrable (fun z => 2*G 0 z-G k z) μ := ((hg 0).const_mul 2).sub (hg k)
  have hm := matrix_cost (c₀) v.2.1 h.cube rfl hk
    (h.response_shifts hj p.arc hr ha hi k hk).2
    (fun l hl => (h.response_shifts hj p.arc hr ha hi l hl).1)
  obtain ⟨U,hu',hb,hv⟩ := hm
  let E := σ^2*(‖u‖*s.reserve)
  let Q := fun z => U z + h.totalBill σ (k₀) z * E
  have he := (h.totalBill_int σ (k₀)).mul_const E
  have hq : Integrable Q ν₀ := hu'.add he
  have hn := reserve_nn s
  have hq' : ∀ z, 0 ≤ Q z := fun z => add_nonneg
    ((norm_nonneg _).trans (hv z)) (mul_nonneg (h.totalBill_nn _ _ z) (by unfold E; positivity))
  have he' : (∫ z, Q z ∂μ) ≤ _ := setIntegral_le_integral hq (.of_forall hq')
    (s := h.safe (k₀))
  rw [hf,hf,hf,← integral_const_mul,← integral_sub ((hg 0).const_mul _) (hg k),
    ← integral_sub h₀ (hg (-k)),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hq.integrableOn ?_).trans (he'.trans ?_)
  · filter_upwards [ae_restrict_mem (h.safe_meas p.bound),
      ae_restrict_of_ae (h.mask_total hw v hj p.arc hs hu hπ ht k hk)] with z hz hZ
    have hc : ‖deltaC (p.insertionAt h v) k z‖ ≤ h.totalBill σ (k₀) z * E := by
      have hh := hZ (h.safe_good hz)
      unfold v at hh
      rw [matrix_weight] at hh
      exact hh
    have hd := (Complex.abs_re_le_norm _).trans hc
    have ht' := (Complex.abs_re_le_norm _).trans (hv z)
    simp only [G,v,Real.norm_eq_abs,p.matrix_test h,Q,deltaC,Complex.add_re,
      Complex.sub_re,two_mul,abs_le] at hd ht' ⊢
    constructor <;> linarith only [hd,ht']
  · unfold Q
    rw [integral_add hu' he,integral_mul_const]
    rw [ht] at hb
    exact add_le_add hb le_rfl

end Shot
end Gauge
end Critical.Shield.Method.Vary
