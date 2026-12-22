import Critical.ResetApproach

/-! Strictness up to the current face is open. The next face need
not satisfy the same cap. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Topology
variable {A R t : ℝ} {D : Set ℝ} {f : ℝ → Trajectory.Body}

theorem variance_cont (s : Gauge W φ m B N) (hf : ContinuousOn f D)
    (hl : ∀ l ∈ D, N ≤ l) (hs : ∀ l ∈ D, Trajectory.Body.Safe β J l (f l)) :
    ContinuousOn (fun l => (s.rolling l (f l)).i.variance) D :=
  (hf.snd.fst.pow 2).congr (fun l h =>
    congrArg (fun w : ℝ => w^2) (s.moving_values id f l (hs l h).toInside (hl l h)).2.1)

private theorem all_tests {I : Set ℝ} (hi : IsCompact I) {F : ℝ × ℝ → ℝ}
    (hc : ContinuousOn F (D ×ˢ I)) (hm : M ∈ D)
    (h : ∀ u ∈ I, F (M,u) < 0) : ∀ᶠ l in 𝓝[D] M, ∀ u ∈ I, F (l,u) < 0 := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp hi
  let G (p : D × I) := F (p.1,p.2)
  have hg : Continuous G :=
    hc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun p => ⟨p.1.property,p.2.property⟩)
  let m₀ : D := ⟨M,hm⟩
  have hh : ∀ᶠ l in 𝓝 m₀, ∀ u, G (l,u) < 0 :=
    (Trajectory.open_tests G hg).mem_nhds (fun u => h _ u.property)
  change ∀ᶠ l in 𝓝[D] (m₀:ℝ), _
  rw [← map_nhds_subtype_val]
  exact eventually_map.mpr (hh.mono fun _ hr u hu => hr ⟨u,hu⟩)

theorem strict_neighborhood (s : Gauge W φ m B N) (hf : ContinuousOn f D)
    (hl : ∀ l ∈ D, N ≤ l) (hu : ∀ l ∈ D, l ≤ (⌊N⌋₊:ℝ)+1)
    (hs : ∀ l ∈ D, Trajectory.Body.Safe β J l (f l)) (hm : M ∈ D)
    (hi : i ≤ s.grid.k) (hc : StrictPrefix (s.rolling M (f M)) P i t A) :
    ∀ᶠ l in 𝓝[D] M, StrictPrefix (s.rolling l (f l)) P i t A := by
  let a l := s.rolling l (f l)
  have hv := variance_cont s hf hl hs
  unfold StrictPrefix
  apply (eventually_all_finite (finite_Iic i)).mpr
  intro j hj
  let I := s.grid.arc j ∩ Iic t
  let F (p : ℝ × ℝ) := |heightAt (a p.1) P j p.2| - A*(a p.1).i.variance
  have hh : ContinuousOn F (D ×ˢ I) :=
    ((s.rolling_joint id f continuousOn_id hf hl hu hs (le_trans hj hi)).mono
      (show D ×ˢ I ⊆ D ×ˢ s.grid.arc j from fun _ h => ⟨h.1,h.2.1⟩)).abs.sub
      (continuousOn_const.mul (hv.comp continuous_fst.continuousOn (fun _ h => h.1)))
  have he := all_tests (M := M) (I := I) (isCompact_Icc.inter_right isClosed_Iic) hh hm
    (fun u hu => sub_neg.mpr (hc j hj u hu.1 hu.2))
  exact he.mono (fun _ hr u hu ht => sub_neg.mp (hr u ⟨hu,ht⟩))

end Critical.Shield.Reset
