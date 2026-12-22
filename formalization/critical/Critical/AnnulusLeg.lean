import Critical.AnnulusSequence

/-! A scale-free factor for the mask variation after one insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularLegFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


structure Leg (h : s.Room w) (j : ℕ) (z : ℕ → Ω)
    (θ : ℕ → ℝ) (a : ℕ → ℕ → Ω) (D : Operator) : Prop where
  ne : ∀ᶠ n in atTop, θ n ≠ 0
  small : Tendsto θ atTop (𝓝 0)
  price : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
    ‖s.potentialAt j w (a n)-s.potentialAt j w z‖ ≤ |θ n| * K
  slope : weak (fun n => (θ n)⁻¹ • (s.potentialAt j w (a n)-s.potentialAt j w z)) atTop D

def Observed (π : ℕ → H →L[ℝ] RealTorusL2) (hj : j ≤ s.grid.k) (z : ℕ → Ω) : Prop :=
  let f := (h.potential_factor hj).choose
  f (h.tape j z) = s.potentialAt j w z ∧
  Derivative f (h.tape j z) ((h.jointInput π hj).grad.D (h.tape j z))

theorem observed (π : ℕ → H →L[ℝ] RealTorusL2) (hj : j ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, h.Observed π hj z :=
  (h.jointInput π hj).value.and (h.jointInput π hj).derivative

theorem leg (hj : j ≤ s.grid.k) (hz : h.Observed π hj z)
    (ha : ∀ n, h.Observed π hj (a n)) (ht : Tendsto θ atTop (𝓝 0))
    (ch : Chord θ (fun n => h.tape j (a n)) (fun _ => h.tape j z)
      (h.tape j z) (h.combined π j d)) :
    h.Leg j z θ a (h.jointRate π j z d) := by
  let f := (h.potential_factor hj).choose
  have hf : LipschitzWith (motionBudget s) f := (h.potential_factor hj).choose_spec.1
  have he : ∀ n, f (h.tape j (a n)) = s.potentialAt j w (a n) := fun n => (ha n).1
  have hx : f (h.tape j z) = s.potentialAt j w z := hz.1
  refine ⟨ch.ne,ht,⟨(motionBudget s:ℝ)*(‖h.combined π j d‖+1),by positivity,?_⟩,?_⟩
  · filter_upwards [ch.bound] with n hn
    rw [← he,← hx]
    exact (hf.norm_sub_le _ _).trans ((mul_le_mul_of_nonneg_left hn
      (NNReal.coe_nonneg _)).trans_eq (by ring))
  have hh := weak_chord hf hz.2 ht ch
  simp only [he,hx] at hh
  rw [jointRate,dif_pos hj]
  exact hh

theorem previous
    (ch : Chord θ (fun n => h.tape (j+1) (a n)) (fun _ => h.tape (j+1) z)
      (h.tape (j+1) z) (h.combined π (j+1) d)) :
    Chord θ (fun n => h.tape j (a n)) (fun _ => h.tape j z)
      (h.tape j z) (h.combined π j d) := by
  refine ⟨ch.ne,tendsto_pi_nhds.mpr ?_,tendsto_const_nhds,tendsto_pi_nhds.mpr ?_⟩
  · intro i
    exact tendsto_pi_nhds.mp ch.fst i.castSucc
  · intro i
    exact tendsto_pi_nhds.mp ch.vel i.castSucc

def auxiliary (s : Gauge W φ m B A) (j : ℕ) (z : ℕ → Ω) :=
  m.input W s.grid ⌊A⌋₊ j (restore W z)

theorem auxiliary_limit (hz : h.Accurate (j+1) z) (ha : ∀ n, h.Accurate (j+1) (a n))
    (hp : π (j+1) d = 0)
    (ch : Chord θ (fun n => h.tape (j+1) (a n)) (fun _ => h.tape (j+1) z)
      (h.tape (j+1) z) (h.combined π (j+1) d)) :
    Tendsto (fun n => (θ n)⁻¹ • (auxiliary s j (a n) - auxiliary s j z)) atTop (𝓝 0) := by
  let i : Fin (j+1+1) := Fin.last (j+1)
  let c := (⌊A⌋₊:ℝ)⁻¹ * (Real.sqrt (s.grid.t (j+1)))^2
  have hv : h.combined π (j+1) d i = 0 := by
    change (h.channels (j+1) i).lift (π (j+1) d) = _
    rw [hp,map_zero]
  have ht := tendsto_pi_nhds.mp ch.vel i
  rw [hv] at ht
  have hh := ((h.channels (j+1) i).signal.subtypeL.continuous.tendsto 0).comp ht
  rw [map_zero] at hh
  have he := hh.const_smul c
  rw [smul_zero] at he
  refine he.congr fun n => ?_
  change c • ((θ n)⁻¹ • ((h.tape (j+1) (a n) i).val - (h.tape (j+1) z i).val)) = _
  rw [ha n i,hz i,smul_comm c,smul_sub]
  rfl

end Room
end Gauge
end Critical.Shield.Method.Vary
