import Critical.JointResidualBudget
import Critical.JointPeelInduction

/-! Separate the two possible limiting heights. The nonlinear estimate
is used only below a fixed, possibly very small, height. -/
noncomputable section
namespace Critical.Shield.Method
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


namespace PointCut
open Set Alarm.Mass.Force

def Above (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ) (x K η : ℝ)
    (e : TailRange) :=
  SmallPoints (supply P) (courseField a j x) (peeling x) (Real.exp x)
    a.i.length (max η (roughThreshold e.f a.i.length 4)) e.z K e.c

def Positive (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) (e : TailRange) : Prop :=
  ∀ K > 0, ∀ η > 0, ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := rates.height φ β J * g^2
    ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
      Past a P j rates e K → FirstAt a P j x → Above a P j x K η e

def Small (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) (e : TailRange) (d : ℝ) : Prop :=
  ∀ K > 0, ∃ η > 0, ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := rates.height φ β J * g^2
    ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
      Past a P j rates e K → FirstAt a P j x →
      ∀ s : PointCut a j x, ∀ {z}, roughThreshold e.f N 4 ≤ z → z ≤ min η e.z →
      ∀ u v : UnitTorus, dist u v / Real.exp x ≤ K*(1+|Real.log z|) → Charges s W φ u v z d

theorem split_step (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) {d : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ e : TailRange, e.z ≤ 1 → e.c ≤ c →
      Positive W φ m L B J rates e → Small W φ m L B J rates e d →
      PointStep W φ m L B J rates e := by
  obtain ⟨c,hc,h⟩ := peel W φ m L B J rates hm hd
  refine ⟨c,hc,?_⟩
  intro e hu he high small K hK
  obtain ⟨η,hη,hl⟩ := small K hK
  filter_upwards [h e.strength hK.le,high K hK η hη,hl,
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

end PointCut
end Critical.Shield.Method

