import Critical.BornTape

/-! The cell estimate for the actual difference of successive potentials,
with the time of the eventual observation as the scaling factor. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal
local instance bornLayerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance layerBornTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 370000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)


open Alarm.Mass Outer
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

theorem increase_cost {R C t : ℝ} (hj : j < r.k) (hr : 0 ≤ R) (ht : 0 < t)
    (he : ∀ k, (supply P).real (m.active W φ i r B c d a hn j k) ≤ R)
    (hb : ∀ z, ‖m.increase W φ i r B c d a hn j z‖ ≤ C) :
    ∃ D, Density.Small (Seed.product P) D ((t*C)^2*81*Real.sqrt R) ∧
      Density.Bounds D (fun z => (t:ℂ) • m.increase W φ i r B c d a hn j z) := by
  let b := r.tiles j
  let F := m.readMask W φ i r B c d a hn j
  have hw := Real.sqrt_pos.mpr (r.pos (j+1))
  have hu : Real.sqrt (r.t (j+1)) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one,by rw [one_pow]; exact r.unit _ hj⟩
  have hm := m.readMask_meas W φ i r B c d a hn j
  have hp (k) : (Seed.product P : Measure (ℕ → Ω)).real (F k) ≤ R :=
    (m.readMask_real W φ i r B c d a hn j k).trans_le (he k)
  refine ⟨_,Density.cell_small b F hw hu hr hm hp (t*C),
    Density.cell_bounds b (Density.touched b F) ?_ ?_ ?_⟩
  · intro f
    let l := m.restored W φ i r B c d a hn
    have hg (k) : Measurable (fun z => ((l k).start.V z f : UnitTorusL2)) :=
      (l k).start.meas f
    have hs : Continuous (fun u : UnitTorusL2 × UnitTorusL2 => (t:ℂ) • (u.1-u.2)) :=
      continuous_const.smul (continuous_fst.sub continuous_snd)
    exact hs.measurable.comp ((hg (j+1)).prodMk (hg j))
  · intro z
    refine (norm_smul_le (t:ℂ) (m.increase W φ i r B c d a hn j z)).trans ?_
    rw [Complex.norm_real,Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left (hb z) ht.le
  · intro z k hk f
    have hh := (insertion_cell i m r B c d a hn j k (m.data W φ i r j (restore W z))
      _ (slice_inside b k f)).2
    rw [ContinuousLinearMap.smul_apply,m.increase_tape,hh,smul_zero]
    intro l hl h'
    exact hk (Set.mem_iUnion.mpr ⟨l,Set.mem_iUnion.mpr ⟨hl,h'⟩⟩)

end Critical.Shield.Method
