import Critical.AnnulusBallMesh

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusBallClosedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem alarmCell_eq (l : ℕ) (i : Fin (s.grid.tiles l).n) :
    h.alarmCell l i = activatedAt (s.grid.pos (l+1)) (h.mask l) i := by
  ext z
  have he := m.active_eq W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
    s.rolling_good.2.1.1 l i
  change restore W z ∈ m.data W φ h.data.i s.grid l ⁻¹' _ ↔ _
  rw [←he,active,Paint.active_iff,Rule.equation]
  rfl

theorem mask_limit {u : ℕ → Input} (g : ∀ i, s.Room (u i))
    (ha : s.Account Y) {l : ℕ} (hl : l < s.grid.k) {z : ℕ → Ω}
    (ht : Tendsto (fun i => |charge Y (g i) h z|) atTop (𝓝 0)) :
    Tendsto (fun i => (g i).mask l z) atTop (𝓝 (h.mask l z)) := by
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
  have h₂ := history_scaled (g i) h z hl.le h₀ h₁
  have h₃ := h₀.trans (le_mul_of_one_le_left ((norm_nonneg _).trans h₁)
    (one_le_pow₀ (le_add_of_nonneg_right (amplification_nonneg m)) (n := l)))
  have hh' := mask_scaled (g i) h hl z switch_exists.choose_spec.1.le
    switch_exists.choose_spec.2 h₃ h₂ x
  rw [← mul_assoc] at hh'
  exact hh'.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hh)


theorem crop_closed {κ H : ℝ} (ha : s.Account Y) (hk : j < s.grid.k)
    (hh : ∃ᶠ u in 𝓝 w, ∃ g : s.Room u,
      Crop W (s.grid.pos (j+1)) (g.mask j) κ A H) :
    Crop W (s.grid.pos (j+1)) (h.mask j) κ A H := by
  obtain ⟨R,hr,hr',he⟩ := scale_window h
  let Good (u : Input) := ∃ g : s.Room u,
    Crop W (s.grid.pos (j+1)) (g.mask j) κ A H ∧ RollingNoise.Box.Fits R g.indexScale
  have ht : ∃ᶠ u in 𝓝 w, Good u := by
    apply (hh.and_eventually he).mono
    rintro u ⟨⟨g,hg⟩,hu⟩
    exact ⟨g,hg,hu g⟩
  let g (u : Input) (hu : Good u) := hu.choose
  intro i x E hE
  have hd : 0 ≤ Real.exp (-κ*A)*(ν₀).real E + Real.exp (-H*A) :=
    add_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg) (Real.exp_pos _).le
  refine Cloud.frequent (C:=Y^14) hd ht
    (fun u hu => activatedAt (s.grid.pos (j+1)) ((g u hu).mask j) i ∩ E)
    (fun u hu => charge Y (g u hu) h) ?_ ?_ ?_
  · intro u hu
    exact charge_second ha (g u hu) h hr hr' hu.choose_spec.2 (he.self_of_nhds h)
  · exact fun _ hu => hu.choose_spec.1 i x E hE
  rintro u hu z ⟨⟨b,hb,hb'⟩,hz⟩ hy
  have hc := ((ContinuousMap.evalCLM ℝ b).continuous.tendsto (h.mask j z)).comp
    (h.mask_limit (fun i => g (u i) (hu i)) ha hk hy)
  filter_upwards [hc.eventually (eventually_ne_nhds hb')] with a h₀
  exact ⟨⟨b,hb,h₀⟩,hz⟩

end Room

end Gauge
end Critical.Shield.Method.Vary

