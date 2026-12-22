import Critical.ModulationOverlap
import Critical.ModulationCell
import Critical.BornLayer

/-! Payment of a single insertion and both of its commutators
at the physical radius of the later observation. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal
local instance modLayerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modLayerTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 370000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)


open Alarm.Mass Outer
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))


open Outer.Modulation Alarm

theorem increase_modulated {R C t : ℝ} (hj : j < r.k) (hr : 0 ≤ R) (ht : 0 < t)
    (hu' : r.t (j+1) ≤ t) (k : Grid 4) (hk : squareSum (periodicFrequency 1 k) ≤ 128)
    (he : ∀ l, (supply P).real (m.active W φ i r B c d a hn j l) ≤ R)
    (hb : ∀ z, ‖m.increase W φ i r B c d a hn j z‖ ≤ C) :
    SparseShifts (Seed.product P) (shift k)
      (fun z => (t:ℂ) • m.increase W φ i r B c d a hn j z) (Real.sqrt t)
      (8000000*Real.sqrt ((t*C)^2*81*Real.sqrt R)) := by
  let b := r.tiles j
  let F := m.readMask W φ i r B c d a hn j
  let T (z) := (t:ℂ) • m.increase W φ i r B c d a hn j z
  have hw := Real.sqrt_pos.mpr (r.pos (j+1))
  have hu : Real.sqrt (r.t (j+1)) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one,by rw [one_pow]; exact r.unit _ hj⟩
  have hm := m.readMask_meas W φ i r B c d a hn j
  have hp (l) : (Seed.product P : Measure (ℕ → Ω)).real (F l) ≤ R :=
    (m.readMask_real W φ i r B c d a hn j l).trans_le (he l)
  have hc : CellAction b F T := by
    constructor
    · intro f
      let l := m.restored W φ i r B c d a hn
      have hg (k) : Measurable (fun z => ((l k).start.V z f : UnitTorusL2)) :=
        (l k).start.meas f
      have hs : Continuous (fun u : UnitTorusL2 × UnitTorusL2 => (t:ℂ) • (u.1-u.2)) :=
        continuous_const.smul (continuous_fst.sub continuous_snd)
      exact hs.measurable.comp ((hg (j+1)).prodMk (hg j))
    · intro z l hl f hf
      have hh := (insertion_cell i m r B c d a hn j l (m.data W φ i r j (restore W z)) f hf).2
      unfold T
      rw [ContinuousLinearMap.smul_apply,m.increase_tape,hh,smul_zero]
      intro l' hl' h'
      exact hl (Set.mem_iUnion.mpr ⟨l',Set.mem_iUnion.mpr ⟨hl',h'⟩⟩)
  have hv (z) : SmoothAt (shift k) (T z) (Real.sqrt t) (8000000*(t*C)) := by
    refine smooth_local k (b := b) hk hw hu (Real.sqrt_le_sqrt hu') ?_ ?_
    · refine (norm_smul_le (t:ℂ) (m.increase W φ i r B c d a hn j z)).trans ?_
      rw [Complex.norm_real,Real.norm_of_nonneg ht.le]
      exact mul_le_mul_of_nonneg_left (hb z) ht.le
    · intro l f hf
      unfold T
      rw [ContinuousLinearMap.smul_apply,m.increase_tape]
      exact (insertion_cell i m r B c d a hn j l (m.data W φ i r j (restore W z)) f hf).1.smul _
  refine hc.shifts k hw hu hr hm hp hv (by positivity) (Real.sqrt_nonneg _) ?_
  rw [mul_pow (8000000:ℝ) (Real.sqrt _),Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

end Critical.Shield.Method
