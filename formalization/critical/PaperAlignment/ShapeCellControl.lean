import PaperAlignment.ShapeHighComplete
import PaperAlignment.ShapePeel
import PaperAlignment.ShapeCellSmall
import PaperAlignment.ShapeAlarmPrefix

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segControlFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ χ : UnitTorusMollifier} {β B L J κ : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

open Alarm.Mass.Force
def SegmentPairStep (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J κ : ℝ)
    (rates : Contact.Rates) (e : TailRange) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := κ * g^2
    ∀ j ≤ a.r.k, ∀ t ∈ a.r.arc j, nearCap a P A g j t → priorSafe a P j →
      MeanUpTo a P j t K e → loadAt (law P : Measure (Space Ω)) (courseField a j t) 2 t ≤ rates.L*g^2/2

namespace PointCut
open Set OffBall

open Alarm.OffBall.Source


def SegmentFirstStep (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J κ : ℝ)
    (rates : Contact.Rates) (e : TailRange) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := κ * g^2
    ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
      Past a P j rates e D →
      (∀ y ∈ a.r.arc j, y ≤ x → FirstAt a P j y → PeelPoints a P j y e.f e.z D e.c) →
      FirstAt a P j x

theorem segment_complete_from (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J κ : ℝ) (rates : Contact.Rates)
    (hm : m.Profiles) (hmv : MovingProbes m) (hT : TalentiSharpSobolev4)
    {d : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ e : TailRange, e.z ≤ 1 → e.c ≤ c →
      ∀ {K₀ : ℝ}, SegmentSmallFrom W φ χ m L B J κ rates e d K₀ →
      ∃ K₁, SegmentPointStepFrom W φ χ m L B J κ rates e K₁ := by
  obtain ⟨c,hc,h⟩ := segment_peel W φ χ m L B J rates hmv hd
  obtain ⟨c',hc',h'⟩ := segment_positive_from W φ χ m L B J κ rates hm hmv hT
  refine ⟨min c c',lt_min hc hc',?_⟩
  intro e hu he K₀ small
  obtain ⟨he,he'⟩ := le_min_iff.mp he
  obtain ⟨H,high⟩ := h' e hu he'
  refine ⟨max K₀ H,?_⟩
  intro K hK hk
  obtain ⟨h₀,hH⟩ := max_le_iff.mp hk
  obtain ⟨η,hη,hl⟩ := small K hK h₀
  filter_upwards [h e.strength hK.le,high K hK hH η hη,hl,
    absorb (C := 4+8*countFactor q) hd e.strength,eventually_ge_atTop (2:ℝ)]
    with N hp hh hs hb hN
  intro t₀ ht₀ a ha ho g A j hj x hx hcap hsafe past first z hz u v hsep
  subst N
  rcases le_total η z with ht|ht
  · exact hh ht₀ a rfl ho j hj x hx hcap hsafe past first z ⟨max_le ht hz.1,hz.2⟩ u v hsep
  obtain ⟨s⟩ := exists_cut (a := a) hN hj hx
  have hn : 1 ≤ a.i.length := by linarith
  have hr : s.Remainder W (segment φ χ t₀ ht₀) e.f (min η e.z) K d := by
    intro w hw hw' u' v' hsep'
    have h₀ := hs ht₀ a rfl ho j hj x hx hcap hsafe past first s hw hw' u' v' hsep'
    exact (h₀.paid ((threshold e.strength hn).trans_le hw) hn hj hx).trans
      ((hb hw).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)))
  have hb' := hp ht₀ rfl ho hj hsafe past.orders hx first ((min_le_right η e.z).trans hu) s hr
  exact (hb' z ⟨hz.1,le_min ht hz.2⟩ u v hsep).trans (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he a.i.length_pos.le)
      (sq_nonneg _))))

private theorem earlier_segment {A g y x : ℝ} {j : ℕ} (h : nearCap a P A g j x)
    (hy : y ∈ a.r.arc j) (hle : y ≤ x) : nearCap a P A g j y := by
  rcases hle.eq_or_lt with rfl|hle
  · exact h
  exact ⟨h.1,fun t ht he => h.2.1 t ht (he.trans hle),
    (h.2.1 y hy hle).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩

theorem segment_control_from {K₀ : ℝ} (h₁ : SegmentFirstStep W φ χ m L B J κ rates e)
    (h₂ : SegmentPointStepFrom W φ χ m L B J κ rates e K₀) (h₃ : SegmentPairStep W φ χ m L B J κ rates e) :
    SegmentPeelControl W φ χ q m L B J κ rates e := by
  obtain ⟨D,_,hf⟩ := h₁
  obtain ⟨H,_,hh⟩ := h₃
  intro K hK
  let R := max (max K K₀) (max D H)
  have hk : K ≤ R := le_max_of_le_left (le_max_left _ _)
  have hk₀ : K₀ ≤ R := le_max_of_le_left (le_max_right _ _)
  have hd : D ≤ R := le_max_of_le_right (le_max_left _ _)
  have hc : H ≤ R := le_max_of_le_right (le_max_right _ _)
  filter_upwards [hf,h₂ R (hK.trans_le hk) hk₀,hh] with N hf hp hi
  intro t₀ ht₀ a ha hr g A
  have hu (j : ℕ) (hj : j ≤ a.r.k) (x : ℝ) (hx : x ∈ a.r.arc j)
      (hcap : nearCap a P A g j x) (hs : priorSafe a P j) :
      LowOrders a P j x g rates ∧ PeelPoints a P j x e.f e.z R e.c := by
    induction j using Nat.strong_induction_on generalizing x with
    | h j ih =>
      have hold (i : ℕ) (hil : i < j) (y : ℝ) (hy : y ∈ a.r.arc i) :
          LowOrders a P i y g rates ∧ PeelPoints a P i y e.f e.z R e.c :=
        ih i hil (hil.le.trans hj) y hy
          ⟨fun l hl => hcap.1 l (hl.trans hil),fun t ht _ => hcap.1 i hil t ht,
            (hcap.1 i hil y hy).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
          (fun l hl => hs l (hl.trans hil))
      have past : Past a P j rates e R :=
        ⟨fun i hil y hy => (hold i hil y hy).1,fun i hil y hy => (hold i hil y hy).2⟩
      have pt (y : ℝ) (hy : y ∈ a.r.arc j) (hle : y ≤ x) :
          FirstAt a P j y → PeelPoints a P j y e.f e.z R e.c :=
        hp ht₀ a ha hr j hj y hy (earlier_segment hcap hy hle) hs past
      have current (y : ℝ) (hy : y ∈ a.r.arc j) (hle : y ≤ x) :
          FirstAt a P j y ∧ PeelPoints a P j y e.f e.z R e.c := by
        have h := hf ht₀ a ha hr j hj y hy (earlier_segment hcap hy hle) hs (past.shrink hd)
          (fun t ht hy' h => shrink (pt t ht (hy'.trans hle) h) hd)
        exact ⟨h,pt y hy hle h⟩
      have hmean : MeanUpTo a P j x H e :=
        ⟨fun i hil y hy => ⟨⟨(hold i hil y hy).1.first⟩,shrink (hold i hil y hy).2 hc⟩,
          fun y hy hle => ⟨⟨(current y hy hle).1⟩,shrink (current y hy hle).2 hc⟩⟩
      obtain ⟨h,h'⟩ := current x hx le_rfl
      exact ⟨⟨h,hi ht₀ a ha hr j hj x hx hcap hs hmean⟩,h'⟩
  intro j hj x hx ht hs
  obtain ⟨h,h'⟩ := hu j hj x hx ht hs
  exact ⟨h,shrink h' hk⟩

end PointCut
end Critical.Shield.Method
