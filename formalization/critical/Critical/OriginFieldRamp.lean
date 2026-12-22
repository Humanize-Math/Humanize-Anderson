import Critical.OriginFieldCore
import Critical.ScoreSwitch

/-! Extend estimates to a full closed plate by approaching an integer
transition from the interior of its fixed mesh. Only the previous
faces are used. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem left_plate (hj : 0 < J) (hn : 64*J < A) (hr : 0 < R)
    (he : M = (⌊A⌋₊:ℝ)+1) (hx : Trajectory.Body.Safe β J M x)
    (hv : Through (s.rolling M x) P y R) :
    ∀ᶠ t in 𝓝[<] M,
      A ≤ t ∧ ⌊t⌋₊ = ⌊A⌋₊ ∧ Trajectory.Body.Safe β J t (ramp M x t) ∧
        Through (s.rolling t (ramp M x t)) P y (2*R) := by
  have hl := (Nat.lt_floor_add_one A).trans_eq he.symm
  have hm := s.pos.trans hl
  let D := {t | A ≤ t ∧ t ≤ M ∧ Trajectory.Body.Safe β J t (ramp M x t)}
  have hM : M ∈ D := ⟨hl.le,le_rfl,by rw [ramp_eq x hm]; exact hx⟩
  have hc : ContinuousOn (ramp M x) D := fun _ h =>
    (ramp_cont x M (s.pos.trans_le h.1)).continuousWithinAt
  have he' : Through (s.rolling M (ramp M x M)) P y (19/20*(2*R)) := by
    rw [ramp_eq x hm]
    intro i hi t ht ht'
    exact (hv i hi t ht ht').trans (mul_le_mul_of_nonneg_right (by linarith only [hr])
      (s.rolling M x).i.variance_pos.le)
  have he₀ := s.rolling_margin (M := id) (f := ramp M x) continuousOn_id hc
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


theorem dense_modes (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : 0 < J) (hn : 64*(2*J) < A)
    (hr : 0 < R) (hp : w ∈ Plate β J A) (hv : Through (s.rolling (-w.1) w.2.1) P y R) :
    ∃ᶠ u in 𝓝 w, s.Room u ∧ A ≤ -u.1 ∧ ⌊-u.1⌋₊ = ⌊A⌋₊ ∧
      Trajectory.Body.Safe β (2*J) (-u.1) u.2.1 ∧
      Through (s.rolling (-u.1) u.2.1) P y (2*R) := by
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
    filter_upwards [ht.eventually hw,left_plate (by positivity) hn hr he hp.2.2 hv]
      with t h₁ h₂
    exact ⟨h₁,by simpa only [f,neg_neg] using h₂⟩
  have hf := (Nat.floor_eq_iff (s.pos.le.trans hp.1)).mpr ⟨(Nat.floor_le s.pos.le).trans hp.1,he⟩
  intro hf'
  obtain ⟨h₀,h₁⟩ := (hw.and hf').self_of_nhds
  refine h₁ ⟨h₀,hp.1,hf,hp.2.2,?_⟩
  intro i hi t ht ht'
  exact (hv i hi t ht ht').trans (mul_le_mul_of_nonneg_right (by linarith only [hr])
    (s.rolling (-w.1) w.2.1).i.variance_pos.le)

open Radii
variable {θ : ℝ}

theorem first_early (p : Fit N A θ) : Real.log (Tangent.Radii.radius N A θ 0) ≤ -A/100 := by
  have hn := zero_lt_one.trans p.positive
  refine (Real.log_le_log (p.pos (Nat.zero_le _)) p.first.2).trans ?_
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hn _).ne',
    Real.log_exp,Real.log_rpow hn]
  linarith only [Real.log_le_sub_one_of_pos hn,p.low,p.positive]

theorem initial_core (hc : Core W φ m B (2*J) (4*R) N) (ha : ActiveCore W φ m B J (4*R) N)
    (hg : ∀ M ≥ N, Nonempty (Gauge W φ m B M))
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : 0 < J) (hn : 64*(2*J) < N)
    (hr : 0 < R) (hu : β ≤ 1/100000000) (hp : w ∈ Plate β J A)
    (hv : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R)) (p : Fit N A θ) :
    let j := s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0))
    let h := hw.self_of_nhds
    h.Activation j (Real.exp (-β*A)) ∧ h.Exclusion j (crudePrice m) := by
  intro j h
  let t := Real.log (Tangent.Radii.radius N A θ 0)
  let r : s.Shot t := s.scheduled p hu (Nat.zero_le _)
  have he : ∃ᶠ u in 𝓝 w, ∃ d : s.Room u,
      d.Activation j (Real.exp (-β*A)) ∧ d.Exclusion j (crudePrice m) := by
    refine (dense_modes hw hj (hn.trans_le p.low) (by positivity) hp hv).mono ?_
    rintro u ⟨d,hl,hf,hs,hh⟩
    obtain ⟨g⟩ := hg _ (p.low.trans hl)
    have hy : t < -β*(-u.1) := by
      have hl' : -u.1 ≤ A+1 := by
        have h₀ := Nat.lt_floor_add_one (-u.1)
        rw [hf] at h₀
        exact h₀.le.trans (add_le_add (Nat.floor_le s.pos.le) le_rfl)
      refine (first_early p).trans_lt ?_
      linarith only [mul_le_mul_of_nonneg_left hl' q.beta.le,
        mul_le_mul_of_nonneg_right hu s.pos.le,hu,p.positive,p.low]
    have hq : Through (g.sample u.2.1) P t (4*R) := by
      apply (s.through g _ hl hf hy).mp
      rw [show 4*R = 2*(2*R) by ring]
      exact fun i hi z hz ht => hh i hi z hz (ht.trans (first_early p))
    exact ⟨d,ha s p.low d g hl hf hs r hy.le hq,hc s p.low d g hl hf hs r hy.le hq⟩
  exact ⟨h.activation_limit r.bound (Real.exp_pos _).le
    (he.mono fun _ ⟨d,hd,_⟩ => ⟨d,hd⟩),
    h.exclusion_limit r.bound (he.mono fun _ ⟨d,_,hd⟩ => ⟨d,hd⟩)⟩

end Gauge
end Critical.Shield.Method.Vary
