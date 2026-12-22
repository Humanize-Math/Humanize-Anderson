import Critical.TransitSparseCrude
import Critical.TransitSparseScarce
import Critical.OriginFieldRamp

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseDenseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
open Room Spatial
variable {Y c D : ℝ} (a : s.Account Y)

def dark (c : ℝ) :=
  {z | ¬ Shade p h c (Real.exp (β*A/500)) z}

theorem dark_zero (he : ActualPulse p h c) :
    (ν₀).real (dark p h c) ≤ Real.exp (-8*A) := by
  obtain ⟨E,_,hh,hf⟩ := he
  refine (measureReal_mono ?_).trans hh
  intro z hz
  by_contra ht
  apply hz
  have hh := hf z
  simpa [Shade,pulseBill,ht] using hh

include a in
theorem dark_closed (hh : ∃ᶠ u in 𝓝 w, ∃ g : s.Room u, ActualPulse p g c) :
    (ν₀).real (dark p h c) ≤ Real.exp (-8*A) := by
  obtain ⟨R,hr,hr',he⟩ := scale_window h
  let Good (u : Input) := ∃ g : s.Room u,
    ActualPulse p g c ∧ RollingNoise.Box.Fits R g.indexScale
  have ht : ∃ᶠ u in 𝓝 w, Good u := by
    apply (hh.and_eventually he).mono
    rintro u ⟨⟨g,hg⟩,hu⟩
    exact ⟨g,hg,hu g⟩
  let g (u : Input) (hu : Good u) := hu.choose
  refine Cloud.frequent (C:=Y^14) (Real.exp_pos _).le ht (fun u hu => dark p (g u hu) c)
    (fun u hu => charge Y (g u hu) h) ?_ ?_ ?_
  · intro u hu
    exact charge_second a (g u hu) h hr hr' hu.choose_spec.2 (he.self_of_nhds h)
  · exact fun u hu => dark_zero p (g u hu) hu.choose_spec.1
  intro u hu z hz hy
  exact shade_open p h a (fun i => g (u i) (hu i)) hz hy

include a in
theorem complete_shade {c' : ℝ}
    (h₁ : ∀ z, Shade p h c' (Real.exp (A/20)) z)
    (hh : ∃ᶠ u in 𝓝 w, ∃ g : s.Room u, ActualPulse p g c) :
    ActualPulse p h (min c c') := by
  let E := toMeasurable ν₀ (dark p h c)
  have he : (ν₀).real E ≤ Real.exp (-8*A) := by
    rw [Measure.real_def,measure_toMeasurable]
    exact dark_closed p h a hh
  refine ⟨E,measurableSet_toMeasurable _ _,he,?_⟩
  intro z
  by_cases hz : z ∈ E
  · have hb : Real.exp (A/20) ≤ pulseBill β A E z := by
      rw [pulseBill,Set.indicator_of_mem hz]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
    exact Shade.mono p h (h₁ z) (min_le_right _ _) (Real.exp_pos _).le hb
  · have hg : Shade p h c (Real.exp (β*A/500)) z := by
      by_contra hd
      exact hz (subset_toMeasurable ν₀ (dark p h c) hd)
    exact Shade.mono p h hg (min_le_left _ _) (Real.exp_pos _).le
      (le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) z))

def Padded (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℝ in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {y : ℝ}
    (p : s.Shot y) (h : s.Room w), w ∈ Plate β J A → ⌊-w.1⌋₊ = ⌊A⌋₊ → -A/100 ≤ y →
      Through (s.rolling (-w.1) w.2.1) P (y-Real.log 2) R → ActualPulse p h c

variable {R : ℝ}

theorem padded_full (hJ : 0 < J) (hR : 0 < R)
    (hr : Padded W φ m B J (2*R)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℝ in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {y : ℝ}
      (p : s.Shot y) (h : s.Room w), w ∈ Plate β J A → -A/100 ≤ y →
        s.BeforeShot w y R → (∀ᶠ u in 𝓝 w, s.Room u) → ActualPulse p h c := by
  obtain ⟨c,hc,he⟩ := hr
  obtain ⟨d,hd,hf⟩ := global_shade W φ m B
  refine ⟨min c d,lt_min hc hd,?_⟩
  filter_upwards [he,hf,account W φ m B,eventually_gt_atTop (64*(2*J))]
    with A he hf ha hL s w y p h hP hx hs hW
  have h₀ : Through (s.rolling (-w.1) w.2.1) P (y-Real.log 2) R :=
    fun i hi t h ht => (s.ratio_le w i t _).mp
      (hs i hi t h (ht.trans_lt (sub_lt_self _ (Real.log_pos (by norm_num)))))
  refine complete_shade p h (ha s) (hf p h) ?_
  refine (dense_modes hW hJ hL hR hP h₀).mono ?_
  rintro u ⟨g,hl',hf,hu,hc⟩
  have h₄ : -u.1 ≤ (⌊A⌋₊:ℝ)+1 := by rw [← hf]; exact (Nat.lt_floor_add_one _).le
  exact ⟨g,he p g ⟨hl',h₄,hu⟩ hf hx hc⟩

end Sparse

end Gauge.Shot
end Critical.Shield.Method.Vary
