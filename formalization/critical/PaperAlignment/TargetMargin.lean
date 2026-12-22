import PaperAlignment.MassInput
import FixedMass.Talenti

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance targetMarginInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable {s : Gauge W φ m B N} {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


variable {A R l r : ℝ} {f : ℝ × ℝ → State}
variable {a : Course (Space Ω) m} {θ S : ℝ}

/-- The budget for the radial growth error is fixed before the cap is chosen. -/
theorem radial_budget (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (d : Family m)
    (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) :
    ∃ S > (0:ℝ), ∀ R : ℝ, ∀ᶠ J in atTop, ∃ A : ℝ, 5*R ≤ A ∧ ∀ᶠ N in atTop,
      ∀ s : Gauge W φ m B N, ∀ x : State, Trajectory.Body.Safe β J N x →
        RadialBound (s.sample x) P S A := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨v,hv⟩ := (uniform_closed W φ m 2 (by norm_num) d hb hT).exists
  obtain ⟨S,hS,hp⟩ := ((eventually_gt_atTop (100*(radialPrice m P (rateAt v)+1))).and
    (eventually_gt_atTop (0:ℝ))).exists
  refine ⟨S,hp,?_⟩
  intro R
  filter_upwards [large_height φ (rateAt v) q.beta (5*R/4)] with J hJ
  obtain ⟨e,h,hmean⟩ := hv J
  refine ⟨(rateAt v).height φ β J,by linarith only [hJ],?_⟩
  filter_upwards [radial_bound (by norm_num) hb d hh hK hk' hT h (hmean K hm)] with N hN
  exact fun g x hx => hN _ (g.at_length x) (g.valid hx) S hS

def HeightCap (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (R : ℝ) : Prop :=
  ∀ i ≤ a.r.k, ∀ t ∈ a.r.arc i, |heightAt a P i t| < R*a.i.variance

theorem HeightCap.stop (h : HeightCap a P R) (ha : R ≤ A) :
    Stop a P (A*a.i.variance) a.r.k (a.r.logPoint a.r.k) := by
  have he (l) (hl : l ≤ a.r.k) (t : ℝ) (ht : t ∈ a.r.arc l) :
      |heightAt a P l t| < A*a.i.variance :=
    (h l hl t ht).trans_le (mul_le_mul_of_nonneg_right ha a.i.variance_pos.le)
  exact ⟨le_rfl,a.r.arc_left _,fun i hi => he i hi.le,fun t ht _ => he _ le_rfl t ht,
      fun hh => (lt_irrefl _ hh).elim⟩

theorem shave_margin (hd : RadialBound a P S A)
    (ha : 5*R ≤ A) (hi : MeanPath.Interior a P R u) (hu : |u| ≤ θ*R)
    (hS : S/10 < (1-θ)*R) : HeightCap a P R := by
  have hs : HeightCap a P (5*R) := hi.bound
  obtain ⟨_,hh⟩ := hd _ _ (hs.stop ha)
  intro i hi' y hy
  have hy' : y ≤ a.r.logPoint a.r.k := by
    rcases hi'.eq_or_lt with rfl|hl
    · rw [a.r.last_arc,mem_singleton_iff] at hy
      exact hy.le
    exact hy.2.trans (a.r.logPoint_mono hl)
  obtain ⟨r⟩ := hh _ hi' _ hy hy'
  have hv := a.i.variance_pos
  suffices |heightAt a P i y / a.i.variance| < R by
    rwa [abs_div,abs_of_pos hv,div_lt_iff₀ hv] at this
  rw [hi.actual,terminalValue] at hu
  by_contra! hbad
  have hp : 0 ≤ |heightAt a P i y/a.i.variance| - r.A/2 - r.J := by
    linarith only [hbad,r.cost,hu,hS,abs_nonneg (heightAt a P a.r.k (a.r.logPoint a.r.k)/a.i.variance)]
  linarith only [mul_le_mul_of_nonneg_right r.run.one_le hp,r.run.growth,hbad,r.cost,hS,hu]

end Gauge
end Critical.Shield.Method.Vary
