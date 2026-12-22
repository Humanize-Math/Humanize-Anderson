import Critical.OriginNoiseRates
import Critical.OriginNoiseBill

/-! Separate the moving mask contribution without replacing it by a
deterministic operator norm on all of the microscopic cells. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originNoiseMeterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem noise_forward (σ : ℝ) (hg : 0 < w.2.1.2.1) :
    forward σ w.2.1.2.1 (0,0,2*w.2.1.2.1^2,0) = Room.noiseMove w := by
  simp [forward,Room.noiseMove]
  field_simp
  ring

theorem initial_split (j : ℕ) (v : Input) (z : ℕ → Ω) :
    h.jet v s.surface j z = h.initialJet v s.surface z + h.earlierJet j v z := by
  rw [h.split_derivative,Room.initialJet,map_sub,multiplication_one,
    Room.roughJet,sub_eq_add_neg,add_assoc]

theorem noise_response (k : I) (z : ℕ → Ω) (hz : z ∈ h.safe (k₀)) :
    p.responseAt h (Room.noiseMove w) k z =
      -(sandwiched (c₀) h.clippedJet k z).re -
        (p.insertionAt h (Room.noiseMove w) k z).re := by
  let v := Room.noiseMove w
  have he (f : UnitTorusDomain) : kineticJet v.2.1 f = 0 := by
    have hh := kineticJet_bound v.2.1 f
    have hv : Trajectory.Body.kinetic v.2.1 = 0 := rfl
    rw [hv,norm_zero,mul_zero,zero_mul] at hh
    exact norm_le_zero_iff.mp hh
  rw [response_test,initial_split,h.initial_noise z (h.safe_good hz).1,testingAt,
    he,zero_add,ContinuousLinearMap.add_apply,inner_add_left,Complex.add_re]
  change -((sandwiched (c₀) h.clippedJet k z).re +
    (p.insertionAt h (Room.noiseMove w) k z).re) = _
  ring

theorem noise_bound (hw : ∀ᶠ u in 𝓝 w, s.Room u) {σ : ℝ}
    (hj : s.grid.firstFace y < s.grid.k) (hr : 0 ≤ R) (ha : h.Activation (k₀) R)
    (hi : h.data.i.ε * φ.radius < 1 / 2)
    (hg : 0 < w.2.1.2.1)
    (hs : 0 < σ) (hu : σ ≤ 1) (hπ : 2*Real.pi*σ ≤ 1) (ht : (c₀).S = σ^2)
    (k : I) (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    let F := p.spectrum h hw σ (0,0,2*w.2.1.2.1^2,0)
    let L := h.liftCost (k₀) R (σ^2)
    |2*F 0-F k-F (-k)| ≤ (16*σ^2*(B/h.data.i.ε^2)*L^2+8*σ^2*h.startCost*L) +
      (∫ z, h.totalBill σ (k₀) z ∂ν₀) * (σ^2*(B/h.data.i.ε^2)) := by
  intro F L
  let v := Room.noiseMove w
  let G := p.responseAt h v
  let μ := (ν₀).restrict (h.safe (k₀))
  have hf (l) : F l = ∫ z, G l z ∂μ := by
    unfold F
    rw [p.spectrum_expansion,noise_forward _ hg]
  have hg (l) : Integrable (G l) μ := p.response_int h hw _ l
  have h₀ : Integrable (fun z => 2*G 0 z-G k z) μ := ((hg 0).const_mul 2).sub (hg k)
  obtain ⟨U,hu',hb,hv⟩ := h.noise_refined hj p.arc hr ha hi k hk
  let D := σ^2*(B/h.data.i.ε^2)
  let Q := fun z => U z + h.totalBill σ (k₀) z * D
  have he := (h.totalBill_int σ (k₀)).mul_const D
  have hq : Integrable Q ν₀ := hu'.add he
  have hn := (s.start 0).hb
  have hq' : ∀ z, 0 ≤ Q z := fun z => add_nonneg
    ((norm_nonneg _).trans (hv z)) (mul_nonneg (h.totalBill_nn _ _ z) (by unfold D; positivity))
  have he' : (∫ z, Q z ∂μ) ≤ _ := setIntegral_le_integral hq (.of_forall hq')
    (s := h.safe (k₀))
  rw [hf,hf,hf,← integral_const_mul,← integral_sub ((hg 0).const_mul _) (hg k),
    ← integral_sub h₀ (hg (-k)),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hq.integrableOn ?_).trans (he'.trans ?_)
  · filter_upwards [ae_restrict_mem (h.safe_meas p.bound),
      ae_restrict_of_ae (h.mask_total hw v hj p.arc hs hu hπ ht k hk)] with z hz hZ
    have hc : ‖deltaC (p.insertionAt h v) k z‖ ≤ h.totalBill σ (k₀) z * D :=
      (hZ (h.safe_good hz)).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (h.noise_weight z (h.safe_good hz).1)
          (sq_nonneg _)) (h.totalBill_nn _ _ z))
    have hd := (Complex.abs_re_le_norm _).trans hc
    have hm := (Complex.abs_re_le_norm _).trans (hv z)
    simp only [G,v,Real.norm_eq_abs,p.noise_response h _ z hz,Q,deltaC,Complex.add_re,
      Complex.sub_re,two_mul,abs_le] at hd hm ⊢
    constructor <;> linarith only [hd,hm]
  · unfold Q
    rw [integral_add hu' he,integral_mul_const]
    change _ ≤ 16*(c₀).S*_*_ + 8*(c₀).S*_*_ at hb
    rw [ht] at hb
    exact add_le_add hb le_rfl

end Shot
end Gauge
end Critical.Shield.Method.Vary
