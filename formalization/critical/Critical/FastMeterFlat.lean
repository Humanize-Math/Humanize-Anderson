import Critical.FastMeterSheet

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastMeterFlatInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {f : ℝ × ℝ → State} {F : State → Coordinates.Kinetic → Fast}

variable {s} in
theorem Motion.constant_mass (h : s.Motion f l r R κ C) (hR : 0 < R)
    (hf : ∀ t y, f (t,y) = f (0,y)) (hc : Continuous c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo l r ∧ Interior (s.sample (f (t,c t))) P R 0)
    (ht : u ∈ Icc (0:ℝ) 1) : c u = c 0 := by
  by_contra he
  let I := Ioo (min (c u) (c 0)) (max (c u) (c 0))
  have hi : (volume : Measure ℝ) I ≠ 0 := by
    have hh : min (c u) (c 0) < max (c u) (c 0) := by
      rcases lt_or_gt_of_ne he with h'|h'
      · rwa [min_eq_left h'.le,max_eq_right h'.le]
      rwa [min_eq_right h'.le,max_eq_left h'.le]
    rw [show I = Ioo (min (c u) (c 0)) (max (c u) (c 0)) from rfl,Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hh)).ne'
  have image (y : ℝ) (hy : y ∈ I) :
      y ∈ Ioo l r ∧ Interior (s.sample (f (0,y))) P R 0 := by
    have hm : y ∈ c '' (Icc 0 u) := by
      rcases lt_or_gt_of_ne he with hu|hu
      · rw [show I = Ioo (min (c u) (c 0)) (max (c u) (c 0)) from rfl,min_eq_left hu.le,max_eq_right hu.le] at hy
        exact intermediate_value_Icc' ht.1 hc.continuousOn (Ioo_subset_Icc_self hy)
      rw [show I = Ioo (min (c u) (c 0)) (max (c u) (c 0)) from rfl,min_eq_right hu.le,max_eq_left hu.le] at hy
      exact intermediate_value_Icc ht.1 hc.continuousOn (Ioo_subset_Icc_self hy)
    obtain ⟨a,ha,rfl⟩ := hm
    have hh := hd a ⟨ha.1,ha.2.trans ht.2⟩
    rw [hf] at hh
    exact hh
  have ha (y : ℝ) (hy : y ∈ I) : s.terminalTest f 0 y = 0 := (image y hy).2.actual.symm
  obtain ⟨y,hy,hb⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hi
    (ae_restrict_of_ae (h.bound 0 (left_mem_Icc.mpr zero_le_one)))
  have hy' := image y hy
  have hx := hb hy'.1 (by rw [ha y hy]; exact hy'.2) (by rwa [ha y hy,abs_zero])
  have hv : s.terminalTest f 0 =ᶠ[𝓝 y] fun _ => 0 :=
    (show ∀ᶠ t in 𝓝 y, t ∈ I from isOpen_Ioo.mem_nhds hy).mono ha
  rw [hv.deriv_eq,deriv_const'] at hx
  exact not_lt.mpr hx (neg_lt_zero.mpr h.positive)

theorem constant_tests {M : ℝ → Coordinates.Kinetic → Fast}
    (h : ∀ t ∈ Icc (0:ℝ) 1, M t = M 0) (a : Coordinates.Kinetic) :
    GridLine.Tests M a 0 0 K N δ := by
  have hz (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : GridLine.velocity M t = 0 := by
    funext b
    have he : (fun r => M r b) =ᶠ[𝓝 t] fun _ => M 0 b :=
      (show ∀ᶠ r in 𝓝 t, r ∈ Icc (0:ℝ) 1 from Icc_mem_nhds ht.1 ht.2).mono
        fun r hr => congrFun (h r hr) b
    rw [GridLine.velocity,he.deriv_eq,deriv_const',Pi.zero_apply]
  refine ⟨⟨0,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩,?_,?_⟩
  · rw [h x hx,h y hy,dist_self]
    positivity
  · filter_upwards with t ht
    rw [hz t ht]
    exact ⟨Or.inl ⟨rfl,rfl⟩,0,by simp,by simp⟩
  refine ⟨-δ/2,by linarith,?_⟩
  filter_upwards with t ht
  rw [hz t ht]
  exact ⟨differentiableOn_const _,fun u _ => by simp⟩

end Gauge
end Critical.Shield.Method.Vary

