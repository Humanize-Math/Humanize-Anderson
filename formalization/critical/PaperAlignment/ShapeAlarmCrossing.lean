import PaperAlignment.ShapeAlarmMoments
import PaperAlignment.ShapeChordWaveChecks
import Critical.RadialTrust
import Critical.RadialInterior
import Critical.ContactSurveyStop

/-! Earliest strict departure on the measured supply. The two sides of a
mesh join are kept separate. The sole overshoot allowance is one variance. -/
noncomputable section
namespace Critical.Shield.Method.MeanPath
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmCrossing : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open OffBall.Source.Scan
variable {a : Course (Space Ω) m} {i j : ℕ} {R A u x y : ℝ}

variable {rates : Contact.Rates} {L κ : ℝ}
open TwoLoop.Return.FinitePart (segment)
variable {e : TailRange}
open Vary.Gauge.Room (segmentD segment_probe)

theorem segment_initial {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0:ℝ) 1)
    (hr : AdmissibleRecord W (segment φ ψ t₀ ht₀) q m L B J a)
    (hu : 2*(max φ.radius ψ.radius+3) < Real.exp a.i.length)
    (hR : J+((segmentD φ ψ)^2+J)/β < 5*R) :
    |heightAt a P 0 (a.r.logPoint 0)| < 5*R*a.i.variance := by
  obtain ⟨N,p,r,h,ht,hp,hd,hc,_,_,rfl⟩ := hr
  change 2*(max φ.radius ψ.radius+3) < Real.exp p.i.length at hu
  rw [show Real.exp p.i.length = 1/p.i.ε from Real.exp_log (one_div_pos.mpr p.i.positive),
    lt_div_iff₀ p.i.positive,mul_comm] at hu
  let χ := segment φ ψ t₀ ht₀
  have h₀ := m.initial_height W χ q p r h ht hp hd (segment_probe φ ψ ht₀ p.i hu) hc.le
  rw [m.track_supply W χ q p r h ht hp hd
    (p.i.y*Real.sqrt p.G.det/p.i.length - 1) (Nat.zero_le _) (r.arc_left 0)] at h₀
  exact h₀.trans_lt (mul_lt_mul_of_pos_right hR p.i.variance_pos)

theorem Inward.before_crossing (hr : Inward a P R κ)
    (hc : ∀ i ≤ a.r.k, ContinuousOn (heightAt a P i) (a.r.arc i))
    (h₀ : |heightAt a P 0 (a.r.logPoint 0)| < 5*R*a.i.variance)
    (he : ∀ j ≤ a.r.k, ∀ t ∈ a.r.arc j,
      nearCap a P (κ*a.i.variance) (coupling a.i.strength a.i.ε) j t →
      priorSafe a P j → |heightAt a P j t| ≤ 5*R*a.i.variance+a.i.variance →
      |heightAt a P j t| < 5*R*a.i.variance) :
    ∃ u, Interior a P R u := by
  have hA := mul_le_mul_of_nonneg_right
    (show 5*R ≤ κ from by linarith only [hr.large,hr.gap]) a.i.variance_pos.le
  have hb : ∀ i ≤ a.r.k, ∀ y ∈ a.r.arc i, |heightAt a P i y| < 5*R*a.i.variance := by
    intro i hi y hy
    by_contra! h
    have hh : a.r.Reaches (heightAt a P) (5*R*a.i.variance) := ⟨i,hi,y,hy,h⟩
    obtain ⟨j,t,hs⟩ := hh.earliest hc
    have ha : withinCap a P (κ*a.i.variance) j :=
      fun l hl u hu => (hs.earlier l hl u hu).trans_le hA
    have hp := hr.reliable.2 j hs.stop ha
    have hz := hs.height (hc j hs.stop) h₀ a.i.variance_pos.le (by
      rintro l rfl
      exact hr.reliable.1 _ hs.stop hp l (Nat.le_succ _) _ (a.r.arc_right l) (a.r.arc_left _))
    exact (not_lt.mpr hs.hit) (he j hs.stop t hs.inside
      ⟨ha,fun u hu hut => (hs.current u hu hut).trans_le hA,
        hz.trans (add_le_add_right hA _)⟩ hp hz)
  exact ⟨_,hr.reliable.2 _ le_rfl (fun l hl u hu => (hb l hl.le u hu).trans_le hA),rfl,hb⟩

end Critical.Shield.Method.MeanPath
end
