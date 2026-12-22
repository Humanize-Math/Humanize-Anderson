import Critical.TransitHorizon


noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitRadiusInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A ρ : ℝ} {f : ℕ}


theorem within_mass {L N x c : ℝ} (p : Record.Point N L)
    (hx : |x| ≤ L*Real.exp (2*N)) (hc : c ∈ uIoo x p.c) : |c| ≤ L*Real.exp (2*N) :=
  abs_le.mpr ⟨(le_min (abs_le.mp hx).1 (abs_le.mp p.mass).1).trans hc.1.le,
    hc.2.le.trans (max_le (abs_le.mp hx).2 (abs_le.mp p.mass).2)⟩

theorem within_radius {x y t : ℝ} (h : |y-x| ≤ t) : uIoo y x ⊆ Ioo (x-t) (x+t) := by
  have ht := (abs_nonneg _).trans h
  apply Ioo_subset_Ioo
  · exact le_min (by linarith only [(abs_le.mp h).1]) (sub_le_self _ ht)
  · exact max_le (by linarith only [(abs_le.mp h).2]) (le_add_of_nonneg_right ht)

theorem check_segment (hs : SeedRange φ (Seed.copy W 0) d.s.β q.L B)
    (bounds : SurveyBounds W φ m (q.L+1) B (Half.Domain W φ m q.L B J A) (|m.badRate|+12))
    (screens : Unbalanced.Screens W φ m q.L B (|m.badRate|+13))
    (hρ : 0 < ρ) (o : Half.Readings W φ m q.L B J A ρ f) :
    ∀ᶠ j in atTop, ∀ l : ℕ, j ≤ l → l ≤ j+1 → ∀ {N : ℝ} (p : Record.Point N q.L),
      scale l ≤ N → N ≤ 2*scale l → ∀ x : ℝ, |x| ≤ q.L*Real.exp (2*N) →
      q.ShortClock p → q.SafeMasses φ W d B s m J A p l (uIoo x p.c) →
      q.Probed φ W d B s m (q.radialChoice d B s) (Half.Domain W φ m q.L B J A)
        p l x ρ (scale j) (f+1) f := by
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (q.short_probes φ W d B s m hs J A)
  filter_upwards [q.check_mass φ W d B s m bounds screens hρ o,
    eventually_ge_atTop j₀] with j hj hj₀
  intro l hl hk N p h₁ h₂ x hx hu hh
  exact hj l hl hk p h₁ h₂ x hx hu.2
    (h₀ l (hj₀.trans hl) p h₁ h₂ hu _ (fun _ hc => within_mass p hx hc) hh)

def FitInterval (J A : ℝ) (j : ℕ) (p z : Record.Box) (t : ℝ) (l : ℕ) : Prop :=
  let r := q.point j z
  let fits := q.SafeMasses φ W d B s m J A r l
  (q.Same j p z → fits (uIoo (q.point j p).c r.c)) ∧
  (¬ q.Same j p z → fits (Ioo (r.c-t) (r.c+t)))

theorem FitInterval.short {q : Chart} {d : LocalPlan (q.rate/2)} {B : ℝ}
    {s : Seed.Plan d.s.β} {m : Method s.setup} {j l : ℕ} {p z : Record.Box} {t : ℝ}
    (h : q.FitInterval φ W d B s m J A j p z t l)
    (hy : |q.align φ W d B s m j p z - (q.point j z).c| ≤ t) :
    q.SafeMasses φ W d B s m J A (q.point j z) l
      (uIoo (q.align φ W d B s m j p z) (q.point j z).c) := by
  by_cases hh : q.Same j p z
  · rw [q.align_same φ W d B s m j p z hh.1 hh.2]
    exact h.1 hh
  exact ⟨fun c hc => (h.2 hh).1 c (within_radius hy hc),
    fun c hc => (h.2 hh).2 c (within_radius hy hc)⟩

end Critical.Trajectory.Chart
