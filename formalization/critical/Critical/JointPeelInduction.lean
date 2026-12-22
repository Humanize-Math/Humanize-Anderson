import Critical.JointPeelStep
import Critical.PairStep

/-! Induction over the mesh. The point estimate on the current arc is
available before the second cumulant is estimated there. -/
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

private theorem leftward {A g y x : ℝ} {j : ℕ} (h : nearCap a P A g j x)
    (hy : y ∈ a.r.arc j) (hle : y ≤ x) : nearCap a P A g j y := by
  rcases hle.eq_or_lt with rfl|hle
  · exact h
  exact ⟨h.1,fun t ht he => h.2.1 t ht (he.trans hle),
    (h.2.1 y hy hle).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩

theorem control (h₁ : FirstStep W φ m L B J rates e)
    (h₂ : PointStep W φ m L B J rates e) (h₃ : PairStep W φ m L B J rates e) :
    PeelControl W φ q m L B J rates e := by
  obtain ⟨D,_,hf⟩ := h₁
  obtain ⟨H,_,hh⟩ := h₃
  intro K hK
  let R := max K (max D H)
  have hk : K ≤ R := le_max_left _ _
  have hd : D ≤ R := le_max_of_le_right (le_max_left _ _)
  have hc : H ≤ R := le_max_of_le_right (le_max_right _ _)
  filter_upwards [hf,h₂ R (hK.trans_le hk),hh] with N hf hp hi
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
        hp a ha hr j hj y hy (leftward hcap hy hle) hs past
      have current (y : ℝ) (hy : y ∈ a.r.arc j) (hle : y ≤ x) :
          FirstAt a P j y ∧ PeelPoints a P j y e.f e.z R e.c := by
        have h := hf a ha hr j hj y hy (leftward hcap hy hle) hs (past.shrink hd)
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

