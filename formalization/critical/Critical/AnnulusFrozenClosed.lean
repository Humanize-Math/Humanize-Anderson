import Critical.AnnulusFrozenLimit
import Critical.AnnulusFrozenTouch
import Critical.AnnulusFrozenMeas
import Critical.TransitCloudClosed

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenClosedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000
set_option synthInstance.maxHeartbeats 96000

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


open Shot Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Room
variable {Y : ℝ} (h : s.Room w)

theorem frozen_crop_closed {κ H : ℝ} (ha : s.Account Y) (hk : j < s.grid.k)
    (hh : ∃ᶠ u in 𝓝 w, ∃ g : s.Room u,
      Crop W (s.grid.pos (j+1)) (g.frozenMask j) κ A H) :
    Crop W (s.grid.pos (j+1)) (h.frozenMask j) κ A H := by
  obtain ⟨R,hr,hr',he⟩ := scale_window h
  let Good (u : Input) := ∃ g : s.Room u,
    Crop W (s.grid.pos (j+1)) (g.frozenMask j) κ A H ∧ RollingNoise.Box.Fits R g.indexScale
  have ht : ∃ᶠ u in 𝓝 w, Good u := by
    apply (hh.and_eventually he).mono
    rintro u ⟨⟨g,hg⟩,hu⟩
    exact ⟨g,hg,hu g⟩
  let g (u : Input) (hu : Good u) := hu.choose
  intro i x E hE
  have hd : 0 ≤ Real.exp (-κ*A)*(ν₀).real E + Real.exp (-H*A) :=
    add_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg) (Real.exp_pos _).le
  refine Cloud.frequent (C:=Y^14) hd ht
    (fun u hu => activatedAt (s.grid.pos (j+1)) ((g u hu).frozenMask j) i ∩ E)
    (fun u hu => charge Y (g u hu) h) ?_ ?_ ?_
  · intro u hu
    exact charge_second ha (g u hu) h hr hr' hu.choose_spec.2 (he.self_of_nhds h)
  · exact fun _ hu => hu.choose_spec.1 i x E hE
  rintro u hu z ⟨⟨b,hb,hb'⟩,hz⟩ hy
  have hc := ((ContinuousMap.evalCLM ℝ b).continuous.tendsto (h.frozenMask j z)).comp
    (h.frozen_mask_limit (fun i => g (u i) (hu i)) ha hk hy)
  filter_upwards [hc.eventually (eventually_ne_nhds hb')] with a h₀
  exact ⟨⟨b,hb,h₀⟩,hz⟩


variable {k n f : ℕ}

theorem frozen_cell_closed {D : ℝ} (hd : 0 ≤ D) (ha : s.Account Y) (hk : k < s.grid.k) (i : Fin (s.grid.tiles k).n)
    (hh : ∃ᶠ u in 𝓝 w, ∃ g : s.Room u, (ν₀).real (g.frozenCell k i) ≤ D) :
    (ν₀).real (h.frozenCell k i) ≤ D := by
  obtain ⟨R,hr,hr',he⟩ := scale_window h
  let Good (u : Input) := ∃ g : s.Room u,
    (ν₀).real (g.frozenCell k i) ≤ D ∧ RollingNoise.Box.Fits R g.indexScale
  have ht : ∃ᶠ u in 𝓝 w, Good u := by
    apply (hh.and_eventually he).mono
    rintro u ⟨⟨g,hg⟩,hu⟩
    exact ⟨g,hg,hu g⟩
  let g (u : Input) (hu : Good u) := hu.choose
  refine Cloud.frequent (C:=Y^14) hd ht (fun u hu => (g u hu).frozenCell k i)
    (fun u hu => charge Y (g u hu) h) ?_ ?_ ?_
  · intro u hu
    exact charge_second ha (g u hu) h hr hr' hu.choose_spec.2 (he.self_of_nhds h)
  · exact fun _ hu => hu.choose_spec.1
  intro u hu z hz hy
  rw [h.frozenCell_eq] at hz
  obtain ⟨b,hb,hb'⟩ := hz
  have hc := ((ContinuousMap.evalCLM ℝ b).continuous.tendsto (h.frozenMask k z)).comp
    (h.frozen_mask_limit (fun i => g (u i) (hu i)) ha hk hy)
  filter_upwards [hc.eventually (eventually_ne_nhds hb')] with a h₀
  rw [Room.frozenCell_eq]
  exact ⟨b,hb,h₀⟩

def frozenCloud (k n f : ℕ) :=
  {z | ¬ Cloud.CompactPast s.grid (fun l => h.frozenMask l z) k n f A}

open scoped ContinuousMap
local instance frozenClosedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance frozenClosedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem frozenCloud_meas (k n f : ℕ) : MeasurableSet (h.frozenCloud k n f) := by
  exact (Cloud.bad_open s.grid k n f A).measurableSet.preimage
    (measurable_pi_lambda _ fun j => (h.frozenMask_meas j).measurable)

private theorem frozen_bad_transfer {u : ℕ → Input} (g : ∀ i, s.Room (u i))
    (ha : s.Account Y) (hk : k < s.grid.k) {z : ℕ → Ω} (hz : z ∈ h.frozenCloud k n f)
    (ht : Tendsto (fun i => |charge Y (g i) h z|) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, z ∈ (g i).frozenCloud k n f := by
  let F (i l : ℕ) := if l ≤ k then (g i).frozenMask l z else h.frozenMask l z
  have he : Tendsto F atTop (𝓝 (fun l => h.frozenMask l z)) := by
    refine tendsto_pi_nhds.mpr fun l => ?_
    by_cases hl : l ≤ k
    · simp only [F,if_pos hl]
      exact h.frozen_mask_limit g ha (hl.trans_lt hk) ht
    simpa only [F, if_neg hl] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => h.frozenMask l z) atTop (𝓝 (h.frozenMask l z)))
  filter_upwards [he.eventually ((Cloud.bad_open s.grid k n f A).mem_nhds hz)] with i hi
  exact fun hu => hi ((Cloud.compact_congr s.grid k n f A (G:=F i)
    (fun l hl => (if_pos hl).symm)).mp hu)

theorem frozen_cloud_closed {D : ℝ} (hd : 0 ≤ D) (ha : s.Account Y) (hk : k < s.grid.k)
    (hh : ∃ᶠ u in 𝓝 w, ∃ g : s.Room u, (ν₀).real (g.frozenCloud k n f) ≤ D) :
    (ν₀).real (h.frozenCloud k n f) ≤ D := by
  obtain ⟨R,hr,hr',he⟩ := scale_window h
  let Good (u : Input) := ∃ g : s.Room u,
    (ν₀).real (g.frozenCloud k n f) ≤ D ∧ RollingNoise.Box.Fits R g.indexScale
  have ht : ∃ᶠ u in 𝓝 w, Good u := by
    apply (hh.and_eventually he).mono
    rintro u ⟨⟨g,hg⟩,hu⟩
    exact ⟨g,hg,hu g⟩
  let g (u : Input) (hu : Good u) := hu.choose
  refine Cloud.frequent (C:=Y^14) hd ht (fun u hu => (g u hu).frozenCloud k n f)
    (fun u hu => charge Y (g u hu) h) ?_ ?_ ?_
  · intro u hu
    exact charge_second ha (g u hu) h hr hr' hu.choose_spec.2 (he.self_of_nhds h)
  · exact fun _ hu => hu.choose_spec.1
  intro u hu z hz hy
  exact h.frozen_bad_transfer (fun i => g (u i) (hu i)) ha hk hz hy

end Room

end Gauge
end Critical.Shield.Method.Vary
