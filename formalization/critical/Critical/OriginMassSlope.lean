import Critical.OriginMaskBudget

/-! Initial mass variation for every physical kinetic readout.
The cost of all earlier differentiated masks is paid with the
actual cell probabilities. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originMassSlopeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "H" => UnitTorusL2
variable {σ : ℝ}

theorem bill_estimate (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : k₀ < s.grid.k)
    (hs : 0 < σ) (hu : σ ≤ 1) (hπ : 2*Real.pi*σ ≤ 1) (ht : (c₀).S = σ^2)
    (k : I) (hk : squareSum (periodicFrequency 1 k) ≤ 128) (z : ℕ → Ω)
    (hz : z ∈ h.safe (k₀)) :
    ‖deltaC (p.insertionAt h (scalarMove σ)) k z‖ ≤ h.totalBill σ (k₀) z := by
  let v := scalarMove σ
  let D (l) := s.update l (h.maskRate l z v (h.jet v s.surface l z))
  let f (i) := (waveAt (c₀) z i : H)
  change ‖secondQuad (∑ l ∈ Finset.range (k₀), D l) f k‖ ≤ _
  rw [secondQuad_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl =>
    h.charged hw hj p.arc hs hu hπ ht k hk z (h.safe_good hz) l (Finset.mem_range.mp hl))

theorem initial_index (fit : Fit N A θ) (hu : β ≤ 1/100000000)
    (s : Gauge W φ m B A) :
    s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0)) < s.grid.k := by
  let σ := Tangent.Radii.radius N A θ 0
  let t := Real.log σ
  have ht := s.scheduled fit hu (Nat.zero_le _)
  have he : t < s.grid.logPoint s.grid.k := by
    have hh : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
    rw [hh]
    have hb : -3*A/4 < -β*A := by nlinarith only [s.pos,mul_le_mul_of_nonneg_right hu s.pos.le]
    exact (Real.log_lt_iff_lt_exp (fit.pos (Nat.zero_le _))).mpr
      (fit.origin.2.trans_lt (Real.exp_lt_exp.mpr hb))
  exact lt_of_le_of_ne ht.bound fun hh => by
    have hm : s.grid.logPoint (s.grid.firstFace t) ≤ t := ht.arc.1
    rw [hh] at hm
    exact not_le.mpr he hm

theorem small_radii (φ : UnitTorusMollifier) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ}, Fit N A θ →
      let σ := Tangent.Radii.radius N A θ 0
      σ ≤ 1 ∧ 2*Real.pi*σ ≤ 1 ∧ Real.exp (-A)*φ.radius < 1/2 := by
  have h₀ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/100:ℝ) 1 zero_lt_one)
  have h₁ := h₀.const_mul (2*Real.pi)
  have h₂ := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const φ.radius
  rw [mul_zero] at h₁
  rw [zero_mul] at h₂
  filter_upwards [h₀.eventually (ge_mem_nhds zero_lt_one),
    h₁.eventually (ge_mem_nhds zero_lt_one),h₂.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with N hn hn' hn''
  intro A θ fit σ
  have he := Real.exp_le_exp.mpr (neg_le_neg fit.low)
  have hm := fit.first.2.trans (mul_le_mul_of_nonneg_right he
    (Real.rpow_nonneg (zero_lt_one.trans fit.positive).le (1/100:ℝ)))
  rw [mul_comm] at hm
  simp only [neg_one_mul] at hn hn'
  exact ⟨hm.trans hn,(mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*Real.pi)).trans hn',
    (mul_le_mul_of_nonneg_right he φ.radius_nonneg).trans_lt hn''⟩

end Shot
end Gauge
end Critical.Shield.Method.Vary
