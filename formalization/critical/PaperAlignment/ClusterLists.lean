import PaperAlignment.ClusterLevels
import PaperAlignment.BlockTrust
import Critical.AnnulusFrozenShield

/-! The radial strip supplies the earlier alarms and the local input
condition used in the simultaneous list estimate. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance clusterListInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 90000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
open Alarm.OffBall Vary MeanPath Spatial

theorem list_inputs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L : ℝ) (hl : 0 ≤ L+1)
    (hu : β ≤ 1/100000000) {H : ℝ} (hH : 0 ≤ H) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      q.δ ≤ β → ∀ A J : ℝ, ∃ κ > 0, ∀ᶠ N in atTop,
      ∀ {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro (L+1) B i)),
      let a := physical W φ m (L+1) B N i c x hG hn r
      AdmissibleRecord W φ q m L B J a → withinCap a P (A*a.i.variance) a.r.k →
      priorSafe a P a.r.k ∧ m.SmallInput W φ i r hn hG c (κ/2) κ H := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [OffBall.clipping W φ hH,eventually_gt_atTop (0:ℝ)] with B hc hb
  intro q m d hh hδ A J
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh])
      (zero_le_one.trans hK)) hk
  obtain ⟨l,hc',ht⟩ := ((uniform_closed W φ m L hl d hb hT).and
    (paper_preceding W φ m L hl d hh hb hδ hu)).exists
  obtain ⟨J',hA,hJ⟩ := ((Vary.large_height φ (rateAt l) q.beta (A/4)).and
    (eventually_ge_atTop J)).exists
  have hA' : A ≤ (rateAt l).height φ β J' := by linarith only [hA]
  obtain ⟨e,he,_⟩ := hc' J'
  obtain ⟨κ,hκ,T,h₀⟩ := he.shield_forbid hl hb d hH hc hT hh hK hk' hm
  refine ⟨κ,hκ,?_⟩
  filter_upwards [ht J',eventually_ge_atTop T] with N hN hT
  intro i c x G hG hn r a ha hcap
  have hn' : a.i.length = N := (scales ha).1.symm
  have ha' := mass_mono ha hJ
  have hpre : withinCap a P ((rateAt l).height φ β J' * a.i.variance) a.r.k :=
    fun i hi t h => (hcap i hi t h).trans_le (mul_le_mul_of_nonneg_right hA' a.i.variance_pos.le)
  have ht := hN a hn' ha' (fun i hi _ => hpre i hi)
  refine ⟨ht,?_⟩
  by_contra hf
  let scope : Course (Space Ω) m → Prop := fun u => u = a
  obtain ⟨v,X,hv,hh⟩ := failed W φ (scope := scope) (c := c) (x := x)
    (hG := hG) (hn := hn) (b := r) rfl ht hf
  have he : v.p = a := v.allowed
  have ho : ObservedRecord W φ q m L B J' (rateAt l) v.p v.j := by
    have hj := v.inside
    rw [he] at hj ⊢
    exact ⟨ha',fun k hk => ht k (hk.trans hj),fun k hk => hpre k (hk.trans_le hj)⟩
  let v' : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B) :=
    ⟨v.p,ho.1.origin,v.j,v.inside,v.u,v.past⟩
  have hn'' : T ≤ v.p.i.length := by rw [he,hn']; exact hT
  exact h₀ v' X hn'' ho
    ⟨hh.1,hh.2.1.shield hκ,hh.2.2⟩

end Critical.Shield.Method
