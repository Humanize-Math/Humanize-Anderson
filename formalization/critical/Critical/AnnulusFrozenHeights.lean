import Critical.RollingJoint
import Critical.AnnulusFrozenMoving

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenHeightsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}

variable (M : ℝ → ℝ) (f : ℝ → State) (hM : ContinuousOn M D) (hf : ContinuousOn f D)
  (hl : ∀ t ∈ D, N ≤ M t) (hu : ∀ t ∈ D, M t ≤ (⌊N⌋₊:ℝ)+1)
  (hs : ∀ t ∈ D, Trajectory.Body.Safe β J (M t) (f t))

include hM hf hl hu hs in
private theorem frozen_countable_joint (hd : D.Countable) (hj : j ≤ s.grid.k) :
    ContinuousOn (fun p : ℝ × ℝ => heightAt (s.lockedRolling (M p.1) (f p.1)) P j p.2)
      (D ×ˢ s.grid.arc j) := by
  have ht : ∀ u ∈ s.grid.arc j, radiusTime u ≤ Real.exp (-2*β*N) := by
    intro x hx
    have hu := (s.grid.onArc hj hx).short
    change RealAxis.HeatSymbol.time (-x) ≤ _ at hu
    rwa [RealAxis.HeatSymbol.time,neg_neg] at hu
  let d := s.path M f hf hl hs
  have hy : ∀ x ∈ D, ∀ u ∈ s.grid.arc j, ∃ y : Contact (Space Ω) β,
      y.a = d.symbol x ∧ y.b = (s.lockedRolling (M x) (f x)).pre j ∧ -y.s = u :=
    fun x hx _ hx' => s.locked_contact (hs x hx) (hl x hx) (hu x hx) hj hx'
  have hm := VaryMatrix.mean_joint_ae (b := fun x => (s.lockedRolling (M x) (f x)).pre j) d
    (law P) (div_nonneg q.setup.bound s.startTime_pos.le)
    (fun x hx => s.locked_bound (hs x hx) (hl x hx) (hu x hx) hj)
    ht hy (s.locked_phases M f hM hf hl hu hs hd hj)
  exact hm.congr (fun z hz => s.locked_height (hs _ hz.1) (hl _ hz.1) (hu _ hz.1) hj hz.2)

private theorem frozen_test_seq {I : Set ℝ} {F : ℝ × ℝ → ℝ}
    (h : ∀ T : Set ℝ, T ⊆ D → T.Countable → ContinuousOn F (T ×ˢ I)) :
    ContinuousOn F (D ×ˢ I) := by
  intro x hx
  refine tendsto_iff_seq_tendsto.mpr ?_
  intro u hu
  let T : Set ℝ := Insert.insert x.1 (Set.range fun n => (u n).1) ∩ D
  have ht : T.Countable := ((Set.countable_range _).insert _).mono inter_subset_left
  have he : x ∈ T ×ˢ I := ⟨⟨mem_insert _ _,hx.1⟩,hx.2⟩
  have h' : Tendsto u atTop (𝓝[T ×ˢ I] x) := by
    obtain ⟨hh,h'⟩ := tendsto_nhdsWithin_iff.mp hu
    refine tendsto_nhdsWithin_iff.mpr ⟨hh,?_⟩
    filter_upwards [h'] with n hn
    exact ⟨⟨mem_insert_of_mem _ (mem_range_self n),hn.1⟩,hn.2⟩
  exact (h T inter_subset_right ht x he).tendsto.comp h'

include hM hf hl hu hs in
theorem locked_joint (hj : j ≤ s.grid.k) :
    ContinuousOn (fun p : ℝ × ℝ => heightAt (s.lockedRolling (M p.1) (f p.1)) P j p.2)
      (D ×ˢ s.grid.arc j) := by
  apply frozen_test_seq
  intro T ht hd
  exact s.frozen_countable_joint M f (hM.mono ht) (hf.mono ht)
    (fun t h => hl t (ht h)) (fun t h => hu t (ht h)) (fun t h => hs t (ht h)) hd hj

end Gauge
end Critical.Shield.Method.Vary
