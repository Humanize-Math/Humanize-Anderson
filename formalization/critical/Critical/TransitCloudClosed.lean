import Critical.TransitCloudClose
import Critical.TransitCloudJoint
import Critical.MeterManySteps

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudClosedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Room
variable {Y : ℝ} {k n f : ℕ} (h : s.Room w)

def cloud (k n f : ℕ) :=
  {z | ¬ Cloud.CompactPast s.grid (fun l => h.mask l z) k n f A}

private theorem bad_transfer {u : ℕ → Input} (g : ∀ i, s.Room (u i))
    (ha : s.Account Y) (hk : k < s.grid.k) {z : ℕ → Ω} (hz : z ∈ h.cloud k n f)
    (ht : Tendsto (fun i => |charge Y (g i) h z|) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, z ∈ (g i).cloud k n f := by
  let F (i l : ℕ) := if l ≤ k then (g i).mask l z else h.mask l z
  have he : Tendsto F atTop (𝓝 (fun l => h.mask l z)) := by
    refine tendsto_pi_nhds.mpr fun l => ?_
    by_cases hl : l ≤ k
    · simp only [F,if_pos hl]
      let L := switch_exists.choose
      let C := gateRate m L*s.grid.t (l+1)*((1+amplification m)^l)
      have hd : 0 ≤ gateRate m L := gateRate_nonneg _ switch_exists.choose_spec.1.le
      have hh : 0 ≤ C := mul_nonneg (mul_nonneg hd (s.grid.pos _).le) (by
        have := amplification_nonneg m
        positivity)
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
        (g := fun i => C*|charge Y (g i) h z|) (fun i => ?_) (by simpa using ht.const_mul C))
      rw [dist_eq_norm]
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
      rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
      have h₀ := covers_matrix ha (g i) h z
      have h₁ := covers_field ha (g i) h z
      have h₂ := history_scaled (g i) h z (hl.trans hk.le) h₀ h₁
      have h₃ := h₀.trans (le_mul_of_one_le_left ((norm_nonneg _).trans h₁)
        (one_le_pow₀ (le_add_of_nonneg_right (amplification_nonneg m)) (n := l)))
      have hh' := mask_scaled (g i) h (hl.trans_lt hk) z switch_exists.choose_spec.1.le
        switch_exists.choose_spec.2 h₃ h₂ x
      rw [← mul_assoc] at hh'
      exact hh'.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hh)
    simpa only [F, if_neg hl] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => h.mask l z) atTop (𝓝 (h.mask l z)))
  filter_upwards [he.eventually ((Cloud.bad_open s.grid k n f A).mem_nhds hz)] with i hi
  exact fun hu => hi ((Cloud.compact_congr s.grid k n f A (G:=F i)
    (fun l hl => (if_pos hl).symm)).mp hu)

theorem cloud_closed {D : ℝ} (hd : 0 ≤ D) (ha : s.Account Y) (hk : k < s.grid.k)
    (hh : ∃ᶠ u in 𝓝 w, ∃ g : s.Room u, (ν₀).real (g.cloud k n f) ≤ D) :
    (ν₀).real (h.cloud k n f) ≤ D := by
  obtain ⟨R,hr,hr',he⟩ := scale_window h
  let Good (u : Input) := ∃ g : s.Room u,
    (ν₀).real (g.cloud k n f) ≤ D ∧ RollingNoise.Box.Fits R g.indexScale
  have ht : ∃ᶠ u in 𝓝 w, Good u := by
    apply (hh.and_eventually he).mono
    rintro u ⟨⟨g,hg⟩,hu⟩
    exact ⟨g,hg,hu g⟩
  let g (u : Input) (hu : Good u) := hu.choose
  refine Cloud.frequent (C:=Y^14) hd ht (fun u hu => (g u hu).cloud k n f)
    (fun u hu => charge Y (g u hu) h) ?_ ?_ ?_
  · intro u hu
    exact charge_second ha (g u hu) h hr hr' hu.choose_spec.2 (he.self_of_nhds h)
  · exact fun _ hu => hu.choose_spec.1
  intro u hu z hz hy
  exact h.bad_transfer (fun i => g (u i) (hu i)) ha hk hz hy

end Room

end Gauge
end Critical.Shield.Method.Vary
