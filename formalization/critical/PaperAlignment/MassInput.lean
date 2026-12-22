import PaperAlignment.TargetMass
import PaperAlignment.SecantDomain

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance massInputFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


/-- Conditions stated before imposing a small mass corridor. -/
def MassInput (β L : ℝ) (x : State) : Prop :=
  0 < x.2.1 ∧ |x.1| ≤ 2*Real.exp (2*L) ∧
  |clock x/L-1| ≤ 2*β/1000 ∧ ‖kinetic x‖ ≤ 1/Real.sqrt L

variable {x : State}

theorem MassInput.inside (hx : MassInput β L x) (hb : β ≤ 1) (hl : 65536 ≤ L) :
    Inside L x := by
  obtain ⟨hg,hm,hc,hk⟩ := hx
  have hp : 0 < L := by linarith only [hl]
  have hw := (Chord.large_window (T:=L) hl le_rfl).1
  have ha := hw.close (kinetic x) (hk.trans_eq (Chord.allowance_norm hp).symm)
  have he : x.2.1 = (Link.point (clock x) (kinetic x) x.1).2.1 := by
    have hh : 0 < root (kinetic x) := by linarith only [ha.1]
    change x.2.1 = Real.sqrt (2*Real.pi^2 * root (kinetic x) /
      (2*Real.pi^2/x.2.1^2 * root (kinetic x)))
    rw [show 2*Real.pi^2 * root (kinetic x) /
      (2*Real.pi^2/x.2.1^2 * root (kinetic x)) = x.2.1^2 by
        have := Real.pi_pos
        field_simp, Real.sqrt_sq hg.le]
  refine ⟨?_,hm,hk.trans (one_div_le_one_div_of_le (by norm_num)
    (Real.le_sqrt_of_sq_le (by linarith only [hl])))⟩
  rw [he]
  exact Link.strength hp (clock_range hb hp hc) ha

theorem MassInput.safe (h : MassInput β L x) (hb : β ≤ 1) (hl : 65536 ≤ L)
    (he : 2*(φ.radius+3) < Real.exp L) (hj : massPrice φ B R < J)
    (hn : N ≤ L) (ht : Through (v.sample x) P (-β*N) R) : Trajectory.Body.Safe β J L x := by
  obtain ⟨hg,hm,hc,hk⟩ := h
  let J₀ := |x.1-1| * (Real.exp (-L))^2/x.2.1^2
  have h₀ : Loose β J₀ L x := by
    refine ⟨MassInput.inside ⟨hg,hm,hc,hk⟩ hb hl,?_,hc,hk⟩
    unfold J₀
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hg).ne',mul_div_cancel_right₀ _ (sq_pos_of_pos (Real.exp_pos _)).ne']
  have hf : Face (v.sample x) (-β*L) (v.sample x).r.k := by
    exact ⟨le_rfl, (show (v.sample x).r.logPoint (v.sample x).r.k = -β*L from
      final_radius (v.sample x)) ▸ (v.sample x).r.arc_left _⟩
  let s := v
  let p := record s.pos x
  let r := s.mesh x
  have hx := h₀
  have hp := hx.principal s.pos s.large
  have hy : (s.sample x).r.logPoint 0 ≤ -β*N :=
    ((s.sample x).r.logPoint_mono (Nat.zero_le _)).trans (hf.inside.1.trans
      (mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr q.beta.le)))
  have hi : |m.track W φ q p r (s.start x) 0 (r.logPoint 0)| ≤ 5*R*p.g^2 := by
    let ξ := p.i.y*Real.sqrt p.G.det/p.i.length - 1
    rw [m.track_supply W φ q p r (s.start x) (s.fits_at x) hp s.step ξ
      (Nat.zero_le _) (r.arc_left 0)]
    exact ht 0 (Nat.zero_le _) _ ((s.sample x).r.arc_left 0) hy
  have h' : 2*(φ.radius+3) < Real.exp p.i.length := by rw [p.size.length]; exact he
  rw [show Real.exp p.i.length = 1/p.i.ε from Real.exp_log (one_div_pos.mpr p.i.positive),
    lt_div_iff₀ p.i.positive,mul_comm] at h'
  have hD := φ.exists_initialNoiseTest_scale.choose_spec.2 _ p.i.positive h'
  have hh : |p.c-1| < J*p.g^2/p.i.ε^2 :=
    (m.recover_mass W φ q p r (s.start x) (s.fits_at x) hp s.step hD hi).trans_lt
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hj (sq_pos_of_pos p.g_positive))
        (sq_pos_of_pos p.i.positive))
  obtain ⟨hc,hg,_⟩ := values s.pos x hx.toInside
  unfold p at hh
  rw [hc,hg,record_scale] at hh
  exact ⟨hx.toInside,hh,hx.clock,hx.small⟩


def CouplingMatrix (β L : ℝ) (x : State) : Prop :=
  0 < x.2.1 ∧ |clock x/L-1| ≤ 2*β/1000 ∧ ‖kinetic x‖ ≤ 1/Real.sqrt L

theorem CouplingMatrix.unit_mass (h : CouplingMatrix β L x) (hb : β ≤ 1)
    (hl : 65536 ≤ L) (hj : 0 < J) : Trajectory.Body.Safe β J L (1,x.2) := by
  obtain ⟨hg,hc,hk⟩ := h
  have hm : |(1:ℝ)| ≤ 2*Real.exp (2*L) := by
    rw [abs_one]
    linarith only [Real.one_le_exp_iff.mpr (by linarith only [hl] : 0 ≤ 2*L)]
  have hs : MassInput β L (1,x.2) := ⟨hg,hm,hc,hk⟩
  refine ⟨hs.inside hb hl,?_,hc,hk⟩
  change |(1:ℝ)-1| < J*x.2.1^2/(Real.exp (-L))^2
  rw [sub_self,abs_zero]
  positivity

theorem ChordStrip.refill {b : State} {ε : ℝ} (w : v.ChordStrip J R A T)
    (h : CouplingMatrix β L x) (hl : 65536 ≤ L) (hk : ‖kinetic b-kinetic x‖ ≤ N^(-ε)) :
    ∃ a : ℝ, (a,x.2) ∈ v.ReadingDomain N J R ε b := by
  have hs := h.unit_mass w.region.small hl (w.region.positive.trans w.region.inside)
  obtain ⟨c,hc⟩ := w.zero_mass hs hs
  have ha := hc.into (b:=b) hk hk (left_mem_Icc.mpr zero_le_one)
  change atChord (1,x.2) (1,x.2) c 0 ∈ v.ReadingDomain N J R ε b at ha
  unfold atChord at ha
  rw [Chord.curve_left (lt_of_lt_of_le (by have := v.pos; positivity)
    (clock_range w.region.small v.pos hs.clock).1) (Chord.safe_positive hs)] at ha
  exact ⟨_,ha⟩

end Gauge
end Critical.Shield.Method.Vary
