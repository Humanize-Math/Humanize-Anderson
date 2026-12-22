import Critical.JointCellLeft
import PaperAlignment.ShapeCellStart
import PaperAlignment.ShapeCellPrior
import PaperAlignment.ShapeCellPulse

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segInFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source


local instance segInSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

open Scan Force
variable {i : ℕ} {l D A K : ℝ}


theorem segment_initial_entries (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (hmv : MovingProbes m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = n →
      AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a →
      Entry (supply P) (courseField a 0 (a.r.logPoint 0)) (a.r.logPoint 0) n C := by
  obtain ⟨D,hD,hp⟩ := Boot.segment_initial_price_point W φ m (L+1) B χ hmv
    (by positivity : 0 ≤ |J| *(2*Real.pi)^2)
  obtain ⟨A,hA,hq⟩ := Boot.segment_initial_linear W φ m (L+1) B χ
    (by positivity : 0 ≤ |J| *(2*Real.pi)^2)
  obtain ⟨K,hK,hu⟩ := segment_uniform_entries W φ χ m L B J
  refine ⟨4*(A+D)+K,by positivity,?_⟩
  filter_upwards [hu,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*Real.pi),
    eventually_ge_atTop (2*((segment φ χ 0 ⟨le_rfl,zero_le_one⟩).radius+3))] with n hu' hn hπ hε
  intro t₀ ht₀ a ha ho
  subst n
  let hs : priorSafe a P 0 := fun _ h => (Nat.not_lt_zero _ h).elim
  let b := visit ho.steps hs
  have heq : Boot.start b = a.r.logPoint 0 := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
    rfl
  obtain ⟨c,hc,hstrength,hsize⟩ := starting_size ho hn
  have hm := (ho.control_stationary hmv (Nat.zero_le _) (a.r.arc_left 0)).1.meas
  have h₀ := hu' ht₀ rfl ho (Nat.zero_le _) (a.r.arc_left 0)
  rw [on_field ho.origin ho.steps hs (a.r.arc_left 0),← heq] at hm h₀ ⊢
  refine Entry.combine (V := fun z => -(b.p.pre 0).V z) (U := Boot.first b)
    hn hA hD hK.le (Boot.first_measurable hc hmv) hm ?_ ?_
    (hq ht₀ (v := b) hc hn hε hstrength hsize)
    (hp ht₀ (v := b) hc hn hπ hε hstrength hsize 8) h₀
  · intro z f
    simp only [Boot.first,ContinuousLinearMap.add_apply,map_add,
      Scan.field_real (full b) ho.origin (Nat.zero_le _) (Boot.start_region b) z f,
      show unitTorusL2Conjugation ((b.p.pre 0).V z f) =
        (b.p.pre 0).V z (unitTorusL2Conjugation f) from ho.origin.real 0 z f]
  · intro z
    change (full b).field 0 (Boot.start b) z = _
    rw [Boot.first,add_comm ((full b).field _ _ z),← add_assoc,neg_add_cancel,zero_add]

end PointCut
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segLeftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source


private theorem seg_current {j : ℕ} {x : ℝ} (s : PointCut a j x) :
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


theorem segment_left_entries (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (hm : m.Profiles) (hmv : MovingProbes m) (e : TailRange) (he : e.z ≤ 1) :
    ∃ K₀ C : ℝ, 0 < K₀ ∧ 0 < C ∧ ∀ᶠ n in atTop,
      ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = n → AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a →
      roughThreshold e.f n 4 ≤ e.z → ∀ {j}, priorSafe a P j →
      ∀ {K}, K₀ ≤ K → ∀ {rates}, Past a P j rates e K →
      ∀ {x}, x ∈ a.r.arc j → ∀ s : PointCut a j x,
      ∀ i, s.first ≤ i → i ≤ j → i < a.r.k →
      Entry (supply P) (courseField a i (s.left i)) (s.left i) n C := by
  obtain ⟨K₀,A,hK₀,hA,hp⟩ := segment_prior_entries W φ χ m L B J e he
  obtain ⟨D,hD,hd⟩ := segment_pulse_price W φ χ m (L+1) B hm
  obtain ⟨U,hU,hu⟩ := segment_uniform_entries W φ χ m L B J
  obtain ⟨F,hF,hf⟩ := segment_initial_entries W φ χ m L B J hmv
  refine ⟨K₀,F+(4*(A+D)+U),hK₀,by positivity,?_⟩
  filter_upwards [hp,hd,hu,hf,eventually_ge_atTop (1:ℝ)] with n hp' hd' hu' hf' hn
  intro t₀ ht₀ a ha ho hz j hs K hk rates past x hx s i h₀ h₁ hi
  subst n
  have hold {l : ℕ} (hl : l < j) (hl' : l < a.r.k) {y : ℝ} (hy : y ∈ a.r.arc l) :
      Entry (supply P) (courseField a l y) y a.i.length A :=
    hp' ht₀ rfl ho hz hl' (fun u hu => hs u (hu.trans hl)) hy hk (past.peel l hl y hy)
  rcases h₁.eq_or_lt with rfl|hlt
  · rw [seg_current]
    cases i with
    | zero =>
      exact Entry.mono hn (hf' ht₀ rfl ho) hF.le (le_add_of_nonneg_right (by positivity))
    | succ i =>
      have he := pulse_entries ho hmv hi hs hn hA.le hD hU.le
        (hold (Nat.lt_succ_self i) (Nat.lt_of_succ_lt hi) (a.r.arc_right i))
        (hd' ht₀ ho.origin rfl i (Nat.lt_of_succ_lt hi) hs 8)
        (hu' ht₀ rfl ho hi.le (a.r.arc_left (i+1)))
      exact Entry.mono hn he (by positivity) (le_add_of_nonneg_left hF.le)
  exact Entry.mono hn (hold hlt hi (s.interval h₀ hlt.le hx).1) hA.le
    (by linarith only [hF,hA,hD,hU])

end PointCut
end Critical.Shield.Method
