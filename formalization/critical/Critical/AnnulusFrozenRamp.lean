import Critical.OriginFieldRamp
import Critical.AnnulusFrozenGate
import Critical.ScoreSwitch

/-! Extend estimates to a full closed plate by approaching an integer
transition from the interior of its fixed mesh. Only the previous
faces are used. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenRampUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Reset (IncomingFacts)
variable {v : Gauge W φ m B M} {x : State}


theorem locked_left_plate (hj : 0 < J) (hn : 64*J < A) (hr : 0 < R)
    (he : M = (⌊A⌋₊:ℝ)+1) (hx : Trajectory.Body.Safe β J M x)
    (hv : Through (s.lockedRolling M x) P y R) :
    ∀ᶠ t in 𝓝[<] M,
      A ≤ t ∧ ⌊t⌋₊ = ⌊A⌋₊ ∧ Trajectory.Body.Safe β J t (ramp M x t) ∧
        Through (s.lockedRolling t (ramp M x t)) P y (2*R) := by
  have hl := (Nat.lt_floor_add_one A).trans_eq he.symm
  have hm := s.pos.trans hl
  let D := {t | A ≤ t ∧ t ≤ M ∧ Trajectory.Body.Safe β J t (ramp M x t)}
  have hM : M ∈ D := ⟨hl.le,le_rfl,by rw [ramp_eq x hm]; exact hx⟩
  have hc : ContinuousOn (ramp M x) D := fun _ h =>
    (ramp_cont x M (s.pos.trans_le h.1)).continuousWithinAt
  have he' : Through (s.lockedRolling M (ramp M x M)) P y (19/20*(2*R)) := by
    rw [ramp_eq x hm]
    intro i hi t ht ht'
    exact (hv i hi t ht ht').trans (mul_le_mul_of_nonneg_right (by linarith only [hr])
      (s.lockedRolling M x).i.variance_pos.le)
  have he₀ := s.locked_margin (M := id) (f := ramp M x) continuousOn_id hc
    (fun _ h => h.1) (fun _ h => h.2.1.trans_eq he) (fun _ h => h.2.2)
    (by linarith only [hr] : 0 < 2*R) hM he'
  have ht : ∀ᶠ t in 𝓝[<] M, t ∈ D := by
    have hs := ramp_safe hm hj (hn.trans hl) hx
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (lt_mem_nhds hl),
      hs.filter_mono (nhdsWithin_mono M Iio_subset_Iic_self)] with t ht ht' hs
    exact ⟨ht'.le,le_of_lt ht,hs⟩
  have hle : 𝓝[<] M ≤ 𝓝[D] M :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ht)
  filter_upwards [ht,he₀.filter_mono hle,self_mem_nhdsWithin] with t ht hf hm
  refine ⟨ht.1,(Nat.floor_eq_iff (s.pos.le.trans ht.1)).mpr
    ⟨(Nat.floor_le s.pos.le).trans ht.1,?_⟩,ht.2.2,hf⟩
  exact lt_of_lt_of_eq hm he


theorem locked_dense_modes (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : 0 < J) (hn : 64*(2*J) < A)
    (hr : 0 < R) (hp : w ∈ Plate β J A) (hv : Through (s.lockedRolling (-w.1) w.2.1) P y R) :
    ∃ᶠ u in 𝓝 w, s.Room u ∧ A ≤ -u.1 ∧ ⌊-u.1⌋₊ = ⌊A⌋₊ ∧
      Trajectory.Body.Safe β (2*J) (-u.1) u.2.1 ∧
      Through (s.lockedRolling (-u.1) u.2.1) P y (2*R) := by
  rcases hp.2.1.eq_or_lt with he|he
  · let f (t : ℝ) : Input := (-t,ramp (-w.1) w.2.1 t,w.2.2)
    have hm := hw.self_of_nhds.pos
    have hc : ContinuousAt f (-w.1) := continuousAt_id.neg.prodMk
      ((ramp_cont w.2.1 (-w.1) hm).prodMk continuousAt_const)
    have ht : Tendsto f (𝓝[<] (-w.1)) (𝓝 w) := by
      have heq : f (-w.1) = w := by simp [f,ramp_eq w.2.1 hm]
      have h' : Tendsto f (𝓝[<] (-w.1)) (𝓝 (f (-w.1))) := hc.continuousWithinAt
      rwa [heq] at h'
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [ht.eventually hw,locked_left_plate (by positivity) hn hr he hp.2.2 hv]
      with t h₁ h₂
    exact ⟨h₁,by simpa only [f,neg_neg] using h₂⟩
  have hf := (Nat.floor_eq_iff (s.pos.le.trans hp.1)).mpr ⟨(Nat.floor_le s.pos.le).trans hp.1,he⟩
  intro hf'
  obtain ⟨h₀,h₁⟩ := (hw.and hf').self_of_nhds
  refine h₁ ⟨h₀,hp.1,hf,hp.2.2,?_⟩
  intro i hi t ht ht'
  exact (hv i hi t ht ht').trans (mul_le_mul_of_nonneg_right (by linarith only [hr])
    (s.lockedRolling (-w.1) w.2.1).i.variance_pos.le)

end Gauge
end Critical.Shield.Method.Vary
