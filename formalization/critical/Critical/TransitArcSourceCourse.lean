import Critical.TransitArcSourceCut

/-! Uniform control of the nonconstant projected means using only the preceding low orders. -/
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

theorem PeelControl.low_course (h : PeelControl W φ q m L B J rates e) (d : Family m) :
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, N ≤ a.i.length → a.i.length = a.N →
      ObservedRecord W φ q m L B J rates a (a.r.k-1) →
      ∀ j < a.r.k, ∀ t ∈ a.r.arc j, t ≤ -(2*β)*a.i.length →
      ∀ k, Low k → |(∫ z, obs k (courseField a j t z) ∂supply P) -
        (∫ z, obs 0 (courseField a j t z) ∂supply P)| ≤ meanSize (Tangent.Origin.root N) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (ShortPrefix.deep (show β < 2*β by linarith only [q.beta]))
  have he := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)
  filter_upwards [he.eventually (h.low_modes (scope:=fun _ => True) d),
    eventually_ge_atTop A,eventually_gt_atTop (0:ℝ)] with N hm hn hp a ha heq ho j hj t ht hu k hk
  have hi : a.r.k - 1 < a.r.k := by omega
  let v : Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True) :=
    ⟨a,trivial,a.r.k-1,hi,(a.r.tiles _).label 0,fun j hj => (ho.2.1 j hj).safe⟩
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
  obtain ⟨r⟩ := v.retain ho.1.origin.regular (((a.r.first _ hj.le).trans hl).trans hv)
  obtain ⟨hr,hx⟩ := low_contains r hj ht hv
  have hc : (N^(1/16:ℝ))^16 ≤ a.i.length := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
    exact ha
  have hh := hm v hc ho r _ hr _ hx k hk
  rw [recover_size hp] at hh
  unfold TwoLoop.Physical.M TwoLoop.Physical.X at hh
  rw [← retained_field ho.1.origin r hr hx] at hh
  rw [abs_sub_comm]
  exact hh

end Critical.Shield.Method
