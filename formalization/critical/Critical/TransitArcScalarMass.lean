import Critical.TransitArcOriginColumns
import Critical.TransitArcOriginDecay
import Critical.OriginPointReal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlyMassPointInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent.Origin



namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open TwoLoop TwoLoop.Return TwoLoop.Return.Difference

def EarlyMass (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J N : ℝ)
    (hu : β ≤ 1/100000000) : Prop :=
  ∀ {A θ : ℝ} (s : Gauge W φ m B A) {w : Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (p : Fit N A θ), w ∈ Plate β J A → w.2.1.2.1^2*N ≤ 64 →
    let j := s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0))
    let h := hw.self_of_nhds
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ 1/100 →
    let σ := Tangent.Radii.radius N A θ 0
    let r := s.scheduled p hu (Nat.zero_le _)
    let T := r.massRow h hw σ
    |T (0,1,0,0)+1| ≤ 1/20 ∧ |T (0,0,2*w.2.1.2.1^2,0)| ≤ 1/root N^4 ∧
    ∀ u, |T (0,0,0,u)| ≤ 1/root N^4*‖u‖

theorem early_mass (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, EarlyMass W φ m B J N hu := by
  filter_upwards [Room.initial_decay W φ m B J q.beta,
    Room.noise_small W φ m B J q.beta,Shot.small_radii φ,
    grows.eventually (eventually_ge_atTop (16:ℝ))] with N hD hN hS h₀
  intro A θ s w hw p hp hq j h ha hv σ r T
  let a := h.contact r.bound r.arc
  have hs : 0 < σ := p.pos (Nat.zero_le _)
  have ht : a.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  have hj : j < s.grid.k := Shot.initial_index p hu s
  obtain ⟨hl,hm,hi⟩ := hS p
  have hi' : h.data.i.ε*φ.radius < 1/2 := by
    have hl := (Plate.limits hp ((zero_lt_one.trans p.positive).le.trans p.low)).1
    rw [Room.data,record_scale]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hl))
      φ.radius_nonneg).trans_lt hi
  have hσ := (s.grid.onArc hj.le r.arc).before.trans_eq ht
  have hR := (Real.exp_pos (-β*A)).le
  have hf := h.response_shifts hj r.arc hR ha hi' 0 Shot.low_zero
  have hc := hf.1.zero.pos
  have hd := hf.2.zero.pos
  change 0 ≤ h.liftCost j (Real.exp (-β*A)) a.S at hc
  change 0 ≤ h.fieldCost j (Real.exp (-β*A)) a.S at hd
  rw [ht] at hc hd

  obtain ⟨hl₁,hl₂⟩ := hD h hp p hq j hj hσ ha
  have hrt : 1 ≤ root N := by linarith only [h₀]
  have ht' := zero_lt_one.trans_le hrt
  have ht₄ := pow_pos ht' 4
  have hu₁ := (le_div_iff₀ ht₄).mpr hl₁
  have hu₂ := (le_div_iff₀ ht₄).mpr hl₂
  let L := h.liftCost j (Real.exp (-β*A)) (σ^2)
  change 0 ≤ L at hc
  change (1/σ^2)*(4*σ^2*L*(2+L)) + (∫ z, h.totalBill σ j z ∂ν₀) ≤ _ at hu₁
  rw [show (1/σ^2)*(4*σ^2*L*(2+L)) = 4*L*(2+L) by field_simp; ring] at hu₁
  have hm₀ (X : Velocity MatrixData) : T X = σ^2*r.spectrum h hw σ X 0 := by
    unfold T
    rw [r.massRow_eq]
    exact congrArg (fun t => t * r.spectrum h hw σ X 0) ht
  have hx : σ^2 ≤ 1 := pow_le_one₀ hs.le hl
  refine ⟨?_,?_,?_⟩
  · have hs' := r.scalar_point h hw hj hR ha hi' hs hl hm ht
    have hh := hu₁.trans (div_le_self (by norm_num) (one_le_pow₀ hrt))
    have hv' : (ν₀).real (h.safe j)ᶜ ≤ 1/100 := hv
    have hn : 0 ≤ (ν₀).real (h.safe j)ᶜ := measureReal_nonneg
    rw [measureReal_compl (h.safe_meas hj.le)] at hn hv'
    simp only [Measure.real,measure_univ,ENNReal.toReal_one] at hn hv'
    rw [hm₀]
    change |σ^2*r.spectrum h hw σ (0,1,0,0) 0 + (ν₀).real (h.safe j)| ≤ L*(2+L)+_ at hs'
    rw [abs_le] at hs' ⊢
    unfold Measure.real at hs'
    constructor <;> linarith only [hs',hh,show 0 ≤ L*(2+L) by positivity,hn,hv']
  · have hg : 0 < w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1 ▸ h.data.g_positive
    have hh := r.noise_point h hw hj hR ha hi' hg hs hl hm ht
    have hn := zero_lt_one.trans p.positive
    have h₅ : w.2.1.2.1*root N^50 ≤ 8 := by
      apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
      rw [mul_pow,← pow_mul,show 50*2 = 100 by decide,hundred hn]
      linarith only [hq]
    have hb := (s.start 0).hb
    have hD' : 0 ≤ B/h.data.i.ε^2 := by positivity
    have hT := h.startCost_nn
    have hh' := (le_div_iff₀ (pow_pos ht' 50)).mpr (hN h hp p hq j hj hσ ha)
    have h₆ : 9/root N^50 ≤ 1/root N^4 := by
      rw [div_le_div_iff₀ (by positivity) ht₄,one_mul,mul_comm]
      rw [show (50:ℕ)=4+46 by decide,pow_add]
      exact mul_le_mul_of_nonneg_left ((show (9:ℝ) ≤ root N by linarith only [h₀]).trans
        (le_self_pow₀ hrt (by decide))) ht₄.le
    rw [hm₀]
    refine hh.trans (le_trans ?_ h₆)
    have h₇ := (mul_le_of_le_one_left hg.le hx).trans ((le_div_iff₀ (pow_pos ht' 50)).mpr h₅)
    have h₈ : 0 ≤ σ^2*(B/h.data.i.ε^2)*L^2 := by positivity
    have h₉ : 0 ≤ σ^2*h.startCost*L := by positivity
    change 16*σ^2*(B/h.data.i.ε^2)*L^2+8*σ^2*h.startCost*L+
        (∫ z, h.totalBill σ j z ∂ν₀) * (σ^2*(B/h.data.i.ε^2)) ≤ _ at hh'
    change σ^2*w.2.1.2.1 + (4*σ^2*(B/h.data.i.ε^2)*L^2+2*σ^2*h.startCost*L+
        (∫ z, h.totalBill σ j z ∂ν₀) * (σ^2*(B/h.data.i.ε^2))) ≤ _
    simp only [div_eq_mul_inv] at h₇ h₈ h₉ hh' ⊢
    linarith only [h₇,h₈,h₉,hh',inv_pos.mpr (pow_pos ht' 50)]
  · intro u
    rw [hm₀]
    refine (r.matrix_point h hw hj hR ha hi' hs hl hm ht u).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
    have hf' := mul_le_of_le_one_left hc hx
    have hv' := mul_nonneg (mul_nonneg (sq_nonneg σ) hd) hc
    have hh := hu₂.trans (div_le_div_of_nonneg_right (by norm_num : (1:ℝ)/100 ≤ 1) ht₄.le)
    unfold L at *
    linarith only [hh,hf',hv',hc]

end Gauge
end Critical.Shield.Method.Vary
