import Critical.ScoreHigh
import Critical.ScorePeel
import Critical.RadialUnconditional

/-! At fixed method and sufficiently large covariance budget one
single pointwise tail exponent works in every fixed mass window. -/
noncomputable section
namespace Critical.Shield.Method.SelectionBounds
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source



open PointCut Set Alarm.Mass.Force Point.High Alarm.OffBall MeanPath

theorem common_complete (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (rates : Contact.Rates)
    (hm : m.Profiles) (hmv : MovingProbes m) (hT : TalentiSharpSobolev4)
    {d : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (J : ℝ) (e : TailRange), e.z ≤ 1 → e.c ≤ c →
      ∀ {K₀ : ℝ}, SmallFrom W φ m L B J rates e d K₀ →
      ∃ K₁, PointStepFrom W φ m L B J rates e K₁ := by
  obtain ⟨c,hc,h⟩  := common_peel W φ m L B rates hmv hd
  obtain ⟨c',hc',h'⟩  := common_positive W φ m L B rates hm hmv hT
  refine ⟨min c c',lt_min hc hc',?_⟩
  intro J e hu he K₀ small
  obtain ⟨he,he'⟩ := le_min_iff.mp he
  obtain ⟨H,high⟩ := h' J e hu he'
  refine ⟨max K₀ H,?_⟩
  intro K hK hk
  obtain ⟨h₀,hH⟩ := max_le_iff.mp hk
  obtain ⟨η,hη,hl⟩ := small K hK h₀
  filter_upwards [h J e.strength hK.le,high K hK hH η hη,hl,
    absorb (C := 4+8*countFactor q) hd e.strength,eventually_ge_atTop (2:ℝ)]
    with N hp hh hs hb hN
  intro a ha ho g A j hj x hx hcap hsafe past first z hz u v hsep
  subst N
  rcases le_total η z with ht|ht
  · exact hh a rfl ho j hj x hx hcap hsafe past first z ⟨max_le ht hz.1,hz.2⟩ u v hsep
  obtain ⟨s⟩ := exists_cut (a := a) hN hj hx
  have hn : 1 ≤ a.i.length := by linarith
  have hr : s.Remainder W φ e.f (min η e.z) K d := by
    intro w hw hw' u' v' hsep'
    have h₀ := hs a rfl ho j hj x hx hcap hsafe past first s hw hw' u' v' hsep'
    exact (h₀.paid ((threshold e.strength hn).trans_le hw) hn hj hx).trans
      ((hb hw).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)))
  have hb' := hp rfl ho hj hsafe past.orders hx first ((min_le_right η e.z).trans hu) s hr
  exact (hb' z ⟨hz.1,le_min ht hz.2⟩ u v hsep).trans (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he a.i.length_pos.le)
      (sq_nonneg _))))


theorem stable_control (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ) (hl : 0 ≤ L+1)
    (hm : m.Profiles) (hv : MovingProbes m) (hb : 0 < B) (hT : TalentiSharpSobolev4) :
    ∀ᶠ l in atTop, ∃ e : TailRange, ∀ J : ℝ, PeelControl W φ q m L B J (rateAt l) e := by
  obtain ⟨D,_,h⟩ := uniform_pair_step W φ m L hm hv hb
  filter_upwards [eventually_ge_atTop D] with l hD

  obtain ⟨c,hc,he⟩ := common_complete W φ m L B (rateAt l)
    hm hv hT zero_lt_one
  let e : TailRange := ⟨1,1,c,zero_lt_one,zero_lt_one,hc⟩
  have hu : e.z ≤ 1 := le_rfl
  refine ⟨e,?_⟩
  intro J
  obtain ⟨_,_,hs⟩ := PointCut.small_from W φ m L B J e hm hv hl hb hu zero_lt_one
  obtain ⟨_,hp⟩ := he J e hu le_rfl (hs _)
  exact PointCut.control_from (MeanPath.first W φ m L J _ hm hv hb hu)
    hp (h J _ e (hD.trans (le_max_right _ _)) hu)

end Critical.Shield.Method.SelectionBounds
