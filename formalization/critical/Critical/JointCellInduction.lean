import Critical.JointResidualStep
import Critical.JointPeelInduction

/-! Raise the spatial coefficient once for the simultaneous induction.
The outer result remains valid at every requested coefficient. -/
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
open Set OffBall

open Alarm.OffBall.Source

def PointStepFrom (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) (e : TailRange) (K₀ : ℝ) : Prop :=
  ∀ K > 0, K₀ ≤ K → ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := rates.height φ β J * g^2
    ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
      Past a P j rates e K → FirstAt a P j x → PeelPoints a P j x e.f e.z K e.c

def SmallFrom (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) (e : TailRange) (d K₀ : ℝ) : Prop :=
  ∀ K > 0, K₀ ≤ K → ∃ η > 0, ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := rates.height φ β J * g^2
    ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
      Past a P j rates e K → FirstAt a P j x →
      ∀ s : PointCut a j x, ∀ {z}, roughThreshold e.f N 4 ≤ z → z ≤ min η e.z →
      ∀ u v : UnitTorus, dist u v / Real.exp x ≤ K*(1+|Real.log z|) → Charges s W φ u v z d

theorem split_from (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) {d : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ e : TailRange, e.z ≤ 1 → e.c ≤ c →
      Positive W φ m L B J rates e → ∀ {K₀ : ℝ}, SmallFrom W φ m L B J rates e d K₀ →
      PointStepFrom W φ m L B J rates e K₀ := by
  obtain ⟨c,hc,h⟩ := peel W φ m L B J rates hm hd
  refine ⟨c,hc,?_⟩
  intro e hu he high K₀ small K hK h₀
  obtain ⟨η,hη,hl⟩ := small K hK h₀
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

private theorem earlier_on_arc {A g y x : ℝ} {j : ℕ} (h : nearCap a P A g j x)
    (hy : y ∈ a.r.arc j) (hle : y ≤ x) : nearCap a P A g j y := by
  rcases hle.eq_or_lt with rfl|hle
  · exact h
  exact ⟨h.1,fun t ht he => h.2.1 t ht (he.trans hle),
    (h.2.1 y hy hle).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩

theorem control_from {K₀ : ℝ} (h₁ : FirstStep W φ m L B J rates e)
    (h₂ : PointStepFrom W φ m L B J rates e K₀) (h₃ : PairStep W φ m L B J rates e) :
    PeelControl W φ q m L B J rates e := by
  obtain ⟨D,_,hf⟩ := h₁
  obtain ⟨H,_,hh⟩ := h₃
  intro K hK
  let R := max (max K K₀) (max D H)
  have hk : K ≤ R := le_max_of_le_left (le_max_left _ _)
  have hk₀ : K₀ ≤ R := le_max_of_le_left (le_max_right _ _)
  have hd : D ≤ R := le_max_of_le_right (le_max_left _ _)
  have hc : H ≤ R := le_max_of_le_right (le_max_right _ _)
  filter_upwards [hf,h₂ R (hK.trans_le hk) hk₀,hh] with N hf hp hi
  intro a ha hr g A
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
        hp a ha hr j hj y hy (earlier_on_arc hcap hy hle) hs past
      have current (y : ℝ) (hy : y ∈ a.r.arc j) (hle : y ≤ x) :
          FirstAt a P j y ∧ PeelPoints a P j y e.f e.z R e.c := by
        have h := hf a ha hr j hj y hy (earlier_on_arc hcap hy hle) hs (past.shrink hd)
          (fun t ht hy' h => shrink (pt t ht (hy'.trans hle) h) hd)
        exact ⟨h,pt y hy hle h⟩
      have hmean : MeanUpTo a P j x H e :=
        ⟨fun i hil y hy => ⟨⟨(hold i hil y hy).1.first⟩,shrink (hold i hil y hy).2 hc⟩,
          fun y hy hle => ⟨⟨(current y hy hle).1⟩,shrink (current y hy hle).2 hc⟩⟩
      obtain ⟨h,h'⟩ := current x hx le_rfl
      exact ⟨⟨h,hi a ha hr j hj x hx hcap hs hmean⟩,h'⟩
  intro j hj x hx ht hs
  obtain ⟨h,h'⟩ := hu j hj x hx ht hs
  exact ⟨h,shrink h' hk⟩

end PointCut
end Critical.Shield.Method


