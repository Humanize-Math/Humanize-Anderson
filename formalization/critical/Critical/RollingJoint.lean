import Critical.RollingFlow

/-! Joint continuity of a moving physical sample's scalar cap test.
The countable restriction is removed only after integration. -/
noncomputable section
namespace Critical.Shield.VaryMatrix

open PAM4D FixedMass MeasureTheory Modes Readout Set Filter Topology Seed
open Alarm.Mass Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 450000


variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} {D I : Set ℝ} {b : ℝ → Sample Z}

theorem mean_joint_ae (a : Path D) (Q : ProbabilityMeasure Z)
    {C t : ℝ} (hb : 0 ≤ C) (hu : ∀ x ∈ D, ∀ z, ‖(b x).V z‖ ≤ C)
    (ht : ∀ u ∈ I, radiusTime u ≤ t)
    (hy : ∀ x ∈ D, ∀ u ∈ I, ∃ y : Contact Z δ, y.a = a.symbol x ∧ y.b = b x ∧ -y.s = u)
    (hv : ∀ᵐ z ∂(Q : Measure Z), ContinuousOn (fun x => (b x).V z) D) :
    ContinuousOn (fun p : ℝ × ℝ => arcMean (a.symbol p.1) (b p.1) Q p.2) (D ×ˢ I) := by
  let e := torusOperatorMode 1 (0 : Grid 4)
  have hc : ContinuousOn (fun p : ℝ × ℝ => ∫ z, arcEntry (a.symbol p.1) (b p.1) p.2 z ∂(Q : Measure Z))
      (D ×ˢ I) := by
    apply continuousOn_of_dominated (bound := fun _ => ‖e‖*((C+C*(t/δ)*C)*‖e‖))
    · rintro ⟨x,u⟩ ⟨hx,hu'⟩
      obtain ⟨y,ha,hy,hs⟩ := hy x hx u hu'
      simpa only [ha,hy,hs] using y.arc_meas.aestronglyMeasurable (μ := (Q : Measure Z))
    · rintro ⟨x,u⟩ ⟨hx,hu'⟩
      obtain ⟨y,ha,hy,hs⟩ := hy x hx u hu'
      have hS : y.S ≤ t := by
        change radiusTime (-y.s) ≤ t
        rw [hs]
        exact ht _ hu'
      refine .of_forall fun z => ?_
      have hh := y.arc_bound hb hS z (by rw [hy]; exact hu _ hx z)
      rw [ha,hy,hs] at hh
      exact hh
    · exact integrable_const _
    · filter_upwards [hv] with z hz
      let l := (innerSL ℂ e).comp (ContinuousLinearMap.apply ℂ UnitTorusL2 e)
      have hu' : ContinuousOn (fun p : ℝ × ℝ => -(b p.1).V z) (D ×ˢ I) :=
        (hz.comp continuous_fst.continuousOn (fun _ h => h.1)).neg
      have hi : ∀ p ∈ D ×ˢ I, IsUnit (1 - (-(b p.1).V z)*green (a.symbol p.1) (radiusTime p.2)) := by
        rintro ⟨x,u⟩ ⟨hx,hu''⟩
        obtain ⟨y,ha,hy,hs⟩ := hy x hx u hu''
        have hh := (Alarm.Mass.frozen y.frozen_free (y.inverse z) (y.screened_add z)).1
        rw [← y.green_eq,ha,hy,hs] at hh
        exact hh
      have hh := VaryMass.continuous_inverse hu' a.inverse hi
      have hp := l.continuous.comp_continuousOn hh
      exact hp
  have hr : Continuous (fun x => (radiusTime x:ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun x =>
      (radius_deriv x).continuousAt)
  exact Complex.continuous_re.comp_continuousOn ((hr.comp continuous_snd).continuousOn.mul hc)


end Critical.Shield.VaryMatrix

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
private theorem countable_joint (hd : D.Countable) (hj : j ≤ s.grid.k) :
    ContinuousOn (fun p : ℝ × ℝ => heightAt (s.rolling (M p.1) (f p.1)) P j p.2)
      (D ×ˢ s.grid.arc j) := by
  have ht : ∀ u ∈ s.grid.arc j, radiusTime u ≤ Real.exp (-2*β*N) := by
    intro x hx
    have hu := (s.grid.onArc hj hx).short
    change RealAxis.HeatSymbol.time (-x) ≤ _ at hu
    rwa [RealAxis.HeatSymbol.time,neg_neg] at hu
  let d := s.path M f hf hl hs
  have hy : ∀ x ∈ D, ∀ u ∈ s.grid.arc j, ∃ y : Contact (Space Ω) β,
      y.a = d.symbol x ∧ y.b = (s.rolling (M x) (f x)).pre j ∧ -y.s = u :=
    fun x hx _ hx' => s.rolling_contact (hs x hx) (hl x hx) (hu x hx) hj hx'
  have hm := VaryMatrix.mean_joint_ae (b := fun x => (s.rolling (M x) (f x)).pre j) d
    (law P) (div_nonneg q.setup.bound s.startTime_pos.le)
    (fun x hx => s.rolling_bound (hs x hx) (hl x hx) (hu x hx) hj)
    ht hy (s.rolling_phases M f hM hf hl hu hs hd hj)
  exact hm.congr (fun z hz => s.rolling_height (hs _ hz.1) (hl _ hz.1) (hu _ hz.1) hj hz.2)

private theorem test_on_sequences {I : Set ℝ} {F : ℝ × ℝ → ℝ}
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
theorem rolling_joint (hj : j ≤ s.grid.k) :
    ContinuousOn (fun p : ℝ × ℝ => heightAt (s.rolling (M p.1) (f p.1)) P j p.2)
      (D ×ˢ s.grid.arc j) := by
  apply test_on_sequences
  intro T ht hd
  exact s.countable_joint M f (hM.mono ht) (hf.mono ht)
    (fun t h => hl t (ht h)) (fun t h => hu t (ht h)) (fun t h => hs t (ht h)) hd hj

end Gauge
end Critical.Shield.Method.Vary
