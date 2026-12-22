import Critical.TransitBandGauge
import Critical.TransitArcZeroInput
import Critical.TransitArcAgreement

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcCrossingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

variable {H T D : ℝ} {a : Course (Space Ω) m}
namespace Gauge
open Trajectory.Body.Link

theorem raise_zero (hv : AdmissibleRecord W φ q m 2 B J a) (hr : 0 < R)
    (ha : 5*R ≤ A) (hh : A ≤ H) (h : reading a P R A = 0) :
    reading a P R H = 0 := by
  obtain ⟨i,t,hs⟩ := stop_exists hv (A*a.i.variance)
  have he := hs.reading_eq (R:=R)
  have hf : |Cap.clip R (heightAt a P i t / a.i.variance)| ≤ R := by
    rw [← he,h,abs_zero]
    exact hr.le
  have hi : i = a.r.k := hs.bound.eq_or_lt.resolve_right fun hl => by
    rw [clip_small hr hf,abs_div,abs_of_pos a.i.variance_pos,
      div_le_iff₀ a.i.variance_pos] at hf
    exact (not_lt.mpr ((hs.exit hl).trans hf))
      (mul_lt_mul_of_pos_right (by linarith only [ha,hr]) a.i.variance_pos)
  have hu := mul_le_mul_of_nonneg_right hh a.i.variance_pos.le
  have hs' : Stop a P (H*a.i.variance) i t :=
    ⟨hs.bound,hs.inside,fun l hl u hw => (hs.past l hl u hw).trans_le hu,
      fun u hw hc => (hs.before u hw hc).trans_le hu,fun ht => (ht.ne hi).elim⟩
  exact (hs'.reading_eq (R:=R)).trans (he.symm.trans h)

theorem read_zero (h : MeanPath.Interior a P R 0)
    (hr : 0 < R) (ha : 5*R ≤ A) : reading a P R A = 0 := by
  have he (l) (hl : l ≤ a.r.k) (t : ℝ) (ht : t ∈ a.r.arc l) :
      |heightAt a P l t| < A*a.i.variance :=
    (h.bound l hl t ht).trans_le (mul_le_mul_of_nonneg_right ha a.i.variance_pos.le)
  have hs : Stop a P (A*a.i.variance) a.r.k (a.r.logPoint a.r.k) :=
    ⟨le_rfl,a.r.arc_left _,fun i hi => he i hi.le,fun t ht _ => he _ le_rfl t ht,
      fun hh => (lt_irrefl _ hh).elim⟩
  rw [hs.reading_eq]
  change Cap.clip R (terminalValue a P) = 0
  rw [← h.actual,Cap.clip,min_eq_right (by linarith),max_eq_right (by linarith)]

variable {x : State} {g : Gauge W φ m B N} {β' J' : ℝ}

theorem Region.safe_mass (r : g.Region J R H D T) (hb : β' ≤ β)
    (hx : Trajectory.Body.Safe β' J' N x)
    {c : ℝ} (hc : c ∈ Icc (low N T) (high N T)) :
    Trajectory.Body.Safe β J N (c,x.2) := by
  have hp := g.pos
  have ht := r.positive
  have hj := r.inside
  change c ∈ Icc (1-Link.width T N) (1+Link.width T N) at hc
  have hu : |c-1| ≤ Link.width T N := abs_le.mpr
    ⟨by linarith only [hc.1],by linarith only [hc.2]⟩
  have hm : |c| ≤ 2*Real.exp (2*N) := by
    have hh : Link.width T N ≤ Real.exp (2*N) := by
      unfold Link.width
      rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)* -N = -(2*N) by push_cast; ring,
        Real.exp_neg,div_inv_eq_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le ((div_le_one hp).mpr r.range.room)
    have he := Real.one_le_exp_iff.mpr (by linarith only [hp] : 0 ≤ 2*N)
    rw [abs_le]
    constructor <;> linarith only [he,hh,hc.1,hc.2]
  refine ⟨⟨hx.strength,hm,hx.matrix⟩,hu.trans_lt ?_,
    hx.clock.trans (by linarith only [hb]),hx.small⟩
  refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos (Real.exp_pos _))
  exact (div_lt_div_of_pos_right hj hp).trans_le
    ((by rw [mul_one_div] : J/N = J*(1/N)).trans_le
      (mul_le_mul_of_nonneg_left (variance_window hx.strength hp).1 (ht.trans hj).le))

end Gauge
end Critical.Shield.Method.Vary
