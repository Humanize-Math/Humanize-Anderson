import Critical.TransitArcSourceCourse
import Critical.ClockProfileEven


noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}


open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}


variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))


open TwoLoop.Physical.Projection
variable {b : Visit (law P : Measure (Space Ω)) scope}


open TwoLoop.Physical TwoLoop.Return.Difference
variable {r : b.Retained} {j : ℕ} {t : ℝ}



open Tangent.Cubic.Feed (Low meanSize)

theorem reflected_course (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m} {J : ℝ}, N ≤ a.i.length → a.i.length = a.N →
      AdmissibleRecord W φ q m 2 B J a → priorSafe a P (a.r.k-1) →
      ∀ j < a.r.k, ∀ t ∈ a.r.arc j, t ≤ -(2*β)*a.i.length →
      ∀ k, (∫ z, obs (-k) (courseField a j t z) ∂supply P) =
        (∫ z, obs k (courseField a j t z) ∂supply P) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (ShortPrefix.deep (show β < 2*β by linarith only [q.beta]))
  filter_upwards [eventually_ge_atTop A] with N hn a J ha heq ho hs j hj t ht hu k
  have hi : a.r.k - 1 < a.r.k := by omega
  let v : Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True) :=
    ⟨a,trivial,a.r.k-1,hi,(a.r.tiles _).label 0,fun j hj => (hs j hj).safe⟩
  have hv : radiusTime t ≤ v.cut := by
    refine (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hu) 2).trans ?_
    change _ ≤ (a.i.length^(-20:ℝ) * Real.sqrt (a.r.t (a.r.k-1+1)))^2
    rw [show a.r.k-1+1 = a.r.k by omega,a.r.stop,← heq]
    exact hA _ (hn.trans ha)
  have hl : a.r.t j ≤ radiusTime t := by
    have hh := ht.1
    rw [Mesh.logPoint,min_eq_left hj.le,Real.log_le_iff_le_exp
      (Real.sqrt_pos.mpr (a.r.pos j))] at hh
    exact (Real.sqrt_le_iff.mp hh).2
  obtain ⟨r⟩ := v.retain ho.origin.regular (((a.r.first _ hj.le).trans hl).trans hv)
  obtain ⟨hr,hx⟩ := low_contains r hj ht hv
  have hh := even_mode ho.origin (r:=r) hr hx k
  unfold TwoLoop.Physical.M TwoLoop.Physical.X at hh
  rw [← retained_field ho.origin r hr hx] at hh
  exact hh

end Critical.Shield.Method
