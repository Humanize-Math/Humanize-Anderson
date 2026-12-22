import Critical.JointCellOrigin

/-! No small-height information on the current arc is used. Its
incoming value is covered by the boundary estimates. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source


private theorem current {j : ℕ} {x : ℝ} (s : PointCut a j x) :
    s.left j = a.r.logPoint j := by
  unfold left
  split
  · rename_i he
    cases s with
    | initial _ =>
      change j = 0 at he
      subst j
      rfl
    | mesh i hi _ _ => exact (hi.ne (show j = i from he).symm).elim
  · rfl

theorem left_entries (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (hm : m.Profiles) (hmv : MovingProbes m) (e : TailRange) (he : e.z ≤ 1) :
    ∃ K₀ C : ℝ, 0 < K₀ ∧ 0 < C ∧ ∀ᶠ n in atTop,
      ∀ {a : Course (Space Ω) m}, a.i.length = n → AdmissibleRecord W φ q m L B J a →
      roughThreshold e.f n 4 ≤ e.z → ∀ {j}, priorSafe a P j →
      ∀ {K}, K₀ ≤ K → ∀ {rates}, Past a P j rates e K →
      ∀ {x}, x ∈ a.r.arc j → ∀ s : PointCut a j x,
      ∀ i, s.first ≤ i → i ≤ j → i < a.r.k →
      Entry (supply P) (courseField a i (s.left i)) (s.left i) n C := by
  obtain ⟨K₀,A,hK₀,hA,hp⟩ := prior_entries W φ m L B J e he
  obtain ⟨D,hD,hd⟩ := pulse_price W φ m (L+1) B hm
  obtain ⟨U,hU,hu⟩ := uniform_entries W φ m L B J
  obtain ⟨F,hF,hf⟩ := initial_entries W φ m L B J hmv
  refine ⟨K₀,F+(4*(A+D)+U),hK₀,by positivity,?_⟩
  filter_upwards [hp,hd,hu,hf,eventually_ge_atTop (1:ℝ)] with n hp' hd' hu' hf' hn
  intro a ha ho hz j hs K hk rates past x hx s i h₀ h₁ hi
  subst n
  have hold {l : ℕ} (hl : l < j) (hl' : l < a.r.k) {y : ℝ} (hy : y ∈ a.r.arc l) :
      Entry (supply P) (courseField a l y) y a.i.length A :=
    hp' rfl ho hz hl' (fun u hu => hs u (hu.trans hl)) hy hk (past.peel l hl y hy)
  rcases h₁.eq_or_lt with rfl|hlt
  · rw [current]
    cases i with
    | zero =>
      exact Entry.mono hn (hf' rfl ho) hF.le (le_add_of_nonneg_right (by positivity))
    | succ i =>
      have he := pulse_entries ho hmv hi hs hn hA.le hD hU.le
        (hold (Nat.lt_succ_self i) (Nat.lt_of_succ_lt hi) (a.r.arc_right i))
        (hd' ho.origin rfl i (Nat.lt_of_succ_lt hi) hs 8)
        (hu' rfl ho hi.le (a.r.arc_left (i+1)))
      exact Entry.mono hn he (by positivity) (le_add_of_nonneg_left hF.le)
  exact Entry.mono hn (hold hlt hi (s.interval h₀ hlt.le hx).1) hA.le
    (by linarith only [hF,hA,hD,hU])

end PointCut
end Critical.Shield.Method
