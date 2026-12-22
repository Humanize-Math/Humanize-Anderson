import Critical.AlarmBridgeBill

/-! Continuity of the stopped reading keeps all earlier arcs
strictly below the cap near any interior mass. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeOpenInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 238000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


namespace Ridge
variable {s} {A R l r t c : ℝ} {a : Course (Space Ω) m}
  {f : ℝ × ℝ → State} {F : ℝ → ℝ → ℝ}

private theorem fixed (p : Cap.Sweep R (Function.uncurry F) (Rect l r))
    (hR : 0 < R) (ht : t ∈ Icc 0 1) : ContinuousOn (F t) (Icc l r) := by
  refine Cap.Prefixes.continuous ?_ hR
  intro x hx
  let g (z : ℝ) := (t,z)
  have he : MapsTo g (Icc l r) (Rect l r) := fun _ hz => ⟨ht,hz⟩
  have hc : ContinuousWithinAt g (Icc l r) x :=
    (continuous_const.prodMk continuous_id).continuousWithinAt
  have hh := hc.tendsto_nhdsWithin he
  obtain ⟨u,hu,h⟩ := p.local_prefixes hR (g x) (he hx)
  refine ⟨u ∘ g,hu.comp hc he,?_⟩
  rcases h with h | h
  · exact Or.inl (hh.eventually h)
  · exact Or.inr ⟨h.1,hh.eventually h.2⟩

private theorem agrees (h : Interior a P R u) (ha : 5*R ≤ A) (hu : |u| < R) :
    reading a P R A = u := by
  have hh (i : ℕ) (hi : i ≤ a.r.k) (x : ℝ) (hx : x ∈ a.r.arc i) :=
    (h.bound i hi x hx).trans_le (mul_le_mul_of_nonneg_right ha a.i.variance_pos.le)
  have he : Stop a P (A*a.i.variance) a.r.k (a.r.logPoint a.r.k) :=
    ⟨le_rfl,a.r.arc_left _,fun _ hi => hh _ hi.le,fun _ hx _ => hh _ le_rfl _ hx,
      fun hi => (lt_irrefl _ hi).elim⟩
  rw [he.reading_eq]
  change Cap.clip R (terminalValue a P) = _
  rw [← h.actual,Cap.clip,min_eq_right (by linarith only [hu,(abs_lt.mp hu).2,abs_nonneg u]),
    max_eq_right (by linarith only [hu,(abs_lt.mp hu).1,abs_nonneg u])]

theorem nearby (w : s.Ridge J R A) (ha : 5*R ≤ A) (hf : ContinuousOn f (Rect l r))
    (hs : ∀ z ∈ Rect l r, Trajectory.Body.Safe β J N (f z))
    (ht : t ∈ Icc (0:ℝ) 1) (hc : c ∈ Ioo l r)
    (hi : Interior (s.sample (f (t,c))) P R (s.terminalTest f t c))
    (hu : |s.terminalTest f t c| < R) :
    ∀ᶠ v in 𝓝 c, v ∈ Ioo l r ∧ Interior (s.sample (f (t,v))) P R (s.terminalTest f t v) := by
  have he : s.stopped R A (f (t,c)) = s.terminalTest f t c := agrees hi ha hu
  have hh := (fixed (w.sweep hf hs) w.positive ht).continuousAt
    (mem_of_superset (isOpen_Ioo.mem_nhds hc) Ioo_subset_Icc_self)
  have h₀ : |s.stopped R A (f (t,c))| < R := by rwa [he]
  filter_upwards [isOpen_Ioo.mem_nhds hc,hh.abs.tendsto.eventually (gt_mem_nhds h₀)]
    with v hv hb
  have hx := hs (t,v) ⟨ht,Ioo_subset_Icc_self hv⟩
  have hv' := retained (s.valid hx) w.positive w.gap (w.radial _ hx) hb.le
  exact ⟨hv,by rw [hv'.actual] at hv'; exact hv'⟩

end Ridge
end Gauge
end Critical.Shield.Method.Vary

