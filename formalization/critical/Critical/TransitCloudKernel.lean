import Critical.AlarmOffForbid
import Critical.JointCloudCost

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudKernelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {H M : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {κ : ℝ} {a : Course (Space Ω) m} {k : ℕ}
open Alarm.OffBall


/-- The enlargement covers the whole earlier input sigma algebra, but
only levels before the current contact are priced. -/
def Cloud.LocalPrice (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (a : Course (Space Ω) m) (k : ℕ) (κ H : ℝ) : Prop :=
  ∀ j < k, ∀ u : Fin (a.r.tiles j).n, ∀ l < j, ∀ (y : UnitTorus) (R : ℝ), 0 < R →
    R + m.padding φ a.i a.r l ≤ κ*Real.sqrt (a.r.t (j+1)) →
    ∀ A : Set (Space Ω), m.localized W φ a.i a.r l (testing R y) A →
      (supply P).real ((a.site j u).relaxed ∩ A) ≤
        Real.exp (-κ*a.i.length)*(supply P).real A + Real.exp (-H*a.i.length)

theorem PeelControl.cloud_local (h : PeelControl W φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m)
    (hH : 0 ≤ H) (hc : Clipping W φ H B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) :
    ∃ κ > 0, ∃ T : ℝ, ∀ {a : Course (Space Ω) m} {k : ℕ}, T ≤ a.i.length → k ≤ a.r.k →
      ObservedRecord W φ q m L B J rates a k → Cloud.LocalPrice W φ a k κ H := by
  obtain ⟨κ,hκ,T,h₁⟩ := h.off_forbid hl hb d hH hc hT hh hk hK hk'
  refine ⟨κ,hκ,T,?_⟩
  intro a k ht hbound hobs j hj u l hl' y R hr he A ha
  obtain ⟨ho,hp,hcap⟩ := hobs
  have hprev : priorSafe a P j := fun i hi => hp _ (hi.trans hj)
  let v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B) :=
    ⟨a,ho.origin,j,hj.trans_le hbound,u,fun i hi => (hprev i hi).safe⟩
  have hv : ObservedRecord W φ q m L B J rates v.p v.j :=
    ⟨ho,hprev,fun i hi => hcap i (hi.trans_le (Nat.succ_le_succ hj.le))⟩
  have h₂ := h₁ v A ht hv
  have h₀ : 0 ≤ Real.exp (-κ*a.i.length)*(supply P).real A :=
    mul_nonneg (Real.exp_pos _).le measureReal_nonneg
  rw [Set.inter_comm]
  rcases le_or_gt ((supply P).real A) (Real.exp (-H*a.i.length)) with hA|hA
  · exact (measureReal_mono Set.inter_subset_left).trans (hA.trans (le_add_of_nonneg_left h₀))
  refine le_trans (le_of_not_ge ?_) (le_add_of_nonneg_right (Real.exp_pos _).le)
  exact fun hf => h₂ ⟨hprev,⟨l,hl',y,R,hr,he,ha⟩,hA.le,hf⟩

end Critical.Shield.Method
