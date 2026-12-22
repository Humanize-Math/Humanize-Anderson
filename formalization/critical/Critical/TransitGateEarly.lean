import Critical.TransitGateFollow

/-! A surviving later observation makes the stopped reading at a
well-separated earlier dyadic radius small. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateEarlyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}



variable {D' ζ V E : ℝ}


open Trajectory.Chart



variable {ρ : ℝ}

variable {a : Course (Space Ω) m}

theorem prior_tenth {t : ℝ} (h : Inward a P R A)
    (hs : Through a P y R) (hj : Face a y j)
    (hi : Face a t i) (ht : 10 ≤ y-t) :
    |heightAt a P i t| ≤ R/10*a.i.variance := by
  have he : i ≤ j := by
    by_contra! hji
    have hh := hj.inside.2.trans ((a.r.logPoint_mono hji).trans hi.inside.1)
    linarith only [ht,hh]
  obtain ⟨r⟩ := h.radial y hs j hj i he t hi.inside (by linarith only [ht])
  have hy : |heightAt a P j y/a.i.variance| ≤ 5*R := by
    rw [abs_div,abs_of_pos a.i.variance_pos,div_le_iff₀ a.i.variance_pos]
    exact hs j hj.bound y hj.inside le_rfl
  have h₀ : 100 ≤ Real.exp (2*(y-t)) := by
    rw [two_mul,Real.exp_add]
    have h₁ : 10 ≤ Real.exp (y-t) := by linarith only [ht,Real.add_one_le_exp (y-t)]
    nlinarith only [h₁]
  rw [← div_le_iff₀ a.i.variance_pos,← show |heightAt a P i t/a.i.variance| =
    |heightAt a P i t|/a.i.variance by rw [abs_div,abs_of_pos a.i.variance_pos]]
  by_contra! hh
  have hp : 0 ≤ |heightAt a P i t/a.i.variance|-r.A/2-r.J := by
    linarith only [hh,h.large,r.spare]
  linarith only [mul_le_mul_of_nonneg_right h₀ hp,r.run.growth,hh,hy,h.large,r.spare]

theorem stopped_small (hr : 0 < R) (ha : 6*R ≤ A)
    (h : Through a P (a.r.logPoint a.r.k) R)
    (he : |terminalValue a P| ≤ 21/50*R) : |reading a P R A| ≤ 21/50*R := by
  have hh (i : ℕ) (hi : i ≤ a.r.k) (u : ℝ) (hu : u ∈ a.r.arc i) :
      |heightAt a P i u| < A*a.i.variance :=
    (h i hi u hu (hu.2.trans (a.r.log_terminal _))).trans_lt
      (mul_lt_mul_of_pos_right (by linarith only [hr,ha]) a.i.variance_pos)
  have hs : Stop a P (A*a.i.variance) a.r.k (a.r.logPoint a.r.k) :=
    ⟨le_rfl,a.r.arc_left _,fun i hi => hh i hi.le,fun t ht _ => hh _ le_rfl _ ht,
      fun h => (lt_irrefl _ h).elim⟩
  rw [hs.reading_eq]
  change |Cap.clip R (terminalValue a P)| ≤ 21/50*R
  rw [Cap.clip,min_eq_right (by linarith only [(abs_le.mp he).2,hr]),
    max_eq_right (by linarith only [(abs_le.mp he).1,hr])]
  exact he

theorem GateTip.early_small (h : GateTip W φ m B J R N L x ζ)
    (hw : GateWindow W φ m B J R N) (hm : N ≤ L) (hl : L ≤ 2*N)
    (ht : 10 ≤ -β*N - -β*L) (ha : 6*R ≤ A)
    (w : Gauge W φ m B L) (hv : w.Works J R) : |w.stopped R A x| ≤ 21/50*R := by
  let g := (hw.have_gauges _ hm).some
  have hx : Trajectory.Body.Safe β J L x :=
    ⟨h.safe.toInside,h.safe.bound,h.safe.clock.trans (by linarith only [q.beta]),h.safe.small⟩
  obtain ⟨i,hi⟩ := g.face h.safe (by linarith only [hw.short]) hl (by linarith only [hm])
  rw [show -(β/2)*(2*N) = -β*N by ring] at hi
  obtain ⟨S,hs⟩ := hw.inward hm h.safe g
  have hu : Through (g.sample x) P (-β*N) R := by
    intro j hj t hmem hle
    exact (h.small g j hj t hmem hle).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hw.radius]) (g.sample x).i.variance_pos.le)
  let a := w.sample x
  have hmate := w.mate g x
  have hb (j) (hj : j < a.r.k) (t) (hmem : t ∈ a.r.arc j) :
      |heightAt a P j t| ≤ R/10*a.i.variance := by
    have hle := hmem.2.trans (a.r.log_terminal _)
    change t ≤ (w.sample x).r.logPoint (w.sample x).r.k at hle
    rw [w.terminal] at hle
    rw [show a = w.sample x from rfl,hmate.shared_height hj,hmate.cutoff]
    exact prior_tenth hs hu hi ⟨(hmate.shared _ hj).1,(hmate.shared _ hj).2.1 hmem⟩
      (by linarith only [ht,hle])
  obtain ⟨T,hd⟩ := hv.inward _ hx
  have hk := Half.steps (w.valid hx).origin
  have hp := a.i.variance_pos
  obtain ⟨hsafe,hthrough⟩ := open_to_through hd hk (fun j hj t hmem =>
    (hb j hj t hmem).trans (mul_le_mul_of_nonneg_right (by linarith only [hw.radius]) hp.le))
  refine stopped_small hv.pos ha hthrough ?_
  have hi' : a.r.k-1 < a.r.k := Nat.sub_lt hk Nat.one_pos
  have hh := a.r.arc_right (a.r.k-1)
  rw [Nat.sub_add_cancel hk] at hh
  have hdiff := hd.reliable.1 _ le_rfl hsafe _ hi'.le _ hh (a.r.arc_left _)
  change |heightAt a P _ _ - heightAt a P _ _| ≤ a.i.variance at hdiff
  change |heightAt a P a.r.k (a.r.logPoint a.r.k)/a.i.variance| ≤ _
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [hdiff,hb _ hi' _ hh,hp,mul_le_mul_of_nonneg_right hw.radius hp.le,
    abs_sub_abs_le_abs_sub (heightAt a P a.r.k (a.r.logPoint a.r.k))
      (heightAt a P (a.r.k-1) (a.r.logPoint a.r.k))]

end Critical.Shield.Method.Vary
